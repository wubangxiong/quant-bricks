/* 量化积木 · 批量策略回测引擎
   流程：抓日线 → 随机取参生成策略 → 逐块回测 → 积木展示 → 点击看买卖点
   数据：腾讯日线接口，失败回退种子化模拟行情。纯前端，无外部依赖。 */
(function () {
  'use strict';

  /* ---------- 小工具 ---------- */
  var $ = function (id) { return document.getElementById(id); };
  var clamp = function (v, a, b) { return v < a ? a : v > b ? b : v; };
  var round1 = function (v) { return Math.round(v * 10) / 10; };
  var esc = function (s) {
    return String(s).replace(/[&<>"']/g, function (c) {
      return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c];
    });
  };
  var pct = function (v) { return (v >= 0 ? '+' : '') + v.toFixed(1) + '%'; };
  var pad2 = function (n) { return n < 10 ? '0' + n : '' + n; };
  var clock = function () {
    var d = new Date();
    return pad2(d.getHours()) + ':' + pad2(d.getMinutes()) + ':' + pad2(d.getSeconds());
  };
  var hashStr = function (s) {
    var h = 2166136261;
    for (var i = 0; i < s.length; i++) { h ^= s.charCodeAt(i); h = Math.imul(h, 16777619); }
    return h >>> 0;
  };

  /* ---------- 状态 ---------- */
  var S = {
    code: '600519', name: '', bars: [], sim: false,
    list: [], revealed: 0, cur: -1,
    chart: null, trendChart: null, minute: null,
    speed: 1, genSpeed: 1,
    playing: false, playTimer: null,
    genTimer: null, genToken: 0, busy: false, KWIN: 80
  };

  /* ---------- 指标 ---------- */
  function sma(src, n) {
    var out = new Array(src.length), sum = 0;
    for (var i = 0; i < src.length; i++) {
      sum += src[i];
      if (i >= n) sum -= src[i - n];
      out[i] = i >= n - 1 ? sum / n : null;
    }
    return out;
  }
  function ema(src, n) {
    var k = 2 / (n + 1), out = [], prev = null;
    for (var i = 0; i < src.length; i++) {
      prev = prev == null ? src[i] : src[i] * k + prev * (1 - k);
      out.push(prev);
    }
    return out;
  }
  function rsi(closes, n) {
    var out = new Array(closes.length).fill(null), gain = 0, loss = 0;
    for (var i = 1; i < closes.length; i++) {
      var d = closes[i] - closes[i - 1];
      var g = Math.max(d, 0), l = Math.max(-d, 0);
      if (i <= n) {
        gain += g; loss += l;
        if (i === n) out[i] = 100 - 100 / (1 + (loss === 0 ? 99 : gain / loss));
      } else {
        gain = (gain * (n - 1) + g) / n;
        loss = (loss * (n - 1) + l) / n;
        out[i] = 100 - 100 / (1 + (loss === 0 ? 99 : gain / loss));
      }
    }
    return out;
  }
  function kdj(bars, n) {
    var K = [], D = [], pk = 50, pd = 50;
    for (var i = 0; i < bars.length; i++) {
      var lo = Infinity, hi = -Infinity;
      for (var m = Math.max(0, i - n + 1); m <= i; m++) {
        if (bars[m].low < lo) lo = bars[m].low;
        if (bars[m].high > hi) hi = bars[m].high;
      }
      var rsv = hi === lo ? 50 : (bars[i].close - lo) / (hi - lo) * 100;
      pk = (2 * pk + rsv) / 3;
      pd = (2 * pd + pk) / 3;
      K.push(pk); D.push(pd);
    }
    return { k: K, d: D };
  }
  function boll(closes, n, mult) {
    var mid = sma(closes, n), up = [], lo = [];
    for (var i = 0; i < closes.length; i++) {
      if (mid[i] == null) { up.push(null); lo.push(null); continue; }
      var s = 0;
      for (var m = i - n + 1; m <= i; m++) s += Math.pow(closes[m] - mid[i], 2);
      var sd = Math.sqrt(s / n);
      up.push(mid[i] + mult * sd);
      lo.push(mid[i] - mult * sd);
    }
    return { mid: mid, up: up, lo: lo };
  }
  function atr(bars, n) {
    var out = [], prev = null;
    for (var i = 0; i < bars.length; i++) {
      var tr = i === 0 ? bars[i].high - bars[i].low :
        Math.max(bars[i].high - bars[i].low,
          Math.abs(bars[i].high - bars[i - 1].close),
          Math.abs(bars[i].low - bars[i - 1].close));
      prev = prev == null ? tr : (prev * (n - 1) + tr) / n;
      out.push(prev);
    }
    return out;
  }
  function crossUp(a, b, i) {
    return i > 0 && a[i] != null && b[i] != null && a[i - 1] != null && b[i - 1] != null &&
      a[i] > b[i] && a[i - 1] <= b[i - 1];
  }
  function crossDn(a, b, i) {
    return i > 0 && a[i] != null && b[i] != null && a[i - 1] != null && b[i - 1] != null &&
      a[i] < b[i] && a[i - 1] >= b[i - 1];
  }

  /* ---------- 策略模板（10 类） ----------
     calc(bars, vals) 返回 {buy:bool[], sell:bool[]} */
  var TEMPLATES = [
    {
      id: 'ma', zh: '双均线', grp: '趋势',
      prm: [{ k: '快线', min: 3, max: 20, step: 1 }, { k: '慢线', min: 12, max: 60, step: 2 }],
      fmt: function (v) { return 'MA(' + v[0] + ',' + v[1] + ')'; },
      calc: function (bars, v) {
        var closes = bars.map(function (b) { return b.close; });
        var F = sma(closes, v[0]), L = sma(closes, v[1]);
        var buy = [], sell = [];
        for (var i = 0; i < bars.length; i++) {
          buy.push(crossUp(F, L, i));
          sell.push(crossDn(F, L, i));
        }
        return { buy: buy, sell: sell };
      }
    },
    {
      id: 'rsi', zh: 'RSI 反转', grp: '反转',
      prm: [{ k: '周期', min: 6, max: 20, step: 2 }, { k: '超卖', min: 20, max: 40, step: 2 }, { k: '超买', min: 60, max: 80, step: 2 }],
      fmt: function (v) { return 'RSI(' + v[0] + ') ' + v[1] + '/' + v[2]; },
      calc: function (bars, v) {
        var closes = bars.map(function (b) { return b.close; });
        var R = rsi(closes, v[0]);
        var buy = [], sell = [];
        for (var i = 0; i < bars.length; i++) {
          buy.push(R[i] != null && R[i] < v[1] && (R[i - 1] == null || R[i - 1] >= v[1]));
          sell.push(R[i] != null && R[i] > v[2]);
        }
        return { buy: buy, sell: sell };
      }
    },
    {
      id: 'brk', zh: '通道突破', grp: '突破',
      prm: [{ k: '突破窗口', min: 8, max: 40, step: 2 }, { k: '离场窗口', min: 5, max: 24, step: 1 }],
      fmt: function (v) { return '突破 ' + v[0] + ' / 离场 ' + v[1]; },
      calc: function (bars, v) {
        var buy = [], sell = [];
        for (var i = 0; i < bars.length; i++) {
          var hi = -Infinity, lo = Infinity, j;
          for (j = Math.max(0, i - v[0]); j < i; j++) if (bars[j].high > hi) hi = bars[j].high;
          for (j = Math.max(0, i - v[1]); j < i; j++) if (bars[j].low < lo) lo = bars[j].low;
          buy.push(i > v[0] && bars[i].close > hi);
          sell.push(i > v[1] && bars[i].close < lo);
        }
        return { buy: buy, sell: sell };
      }
    },
    {
      id: 'mom', zh: '动量追击', grp: '动量',
      prm: [{ k: '周期', min: 5, max: 30, step: 1 }, { k: '阈值', min: 1, max: 8, step: 1 }],
      fmt: function (v) { return 'MOM(' + v[0] + ') > ' + v[1] + '%'; },
      calc: function (bars, v) {
        var closes = bars.map(function (b) { return b.close; });
        var buy = [], sell = [];
        for (var i = 0; i < bars.length; i++) {
          var m = i >= v[0] ? (closes[i] / closes[i - v[0]] - 1) * 100 : null;
          var p = i > v[0] ? (closes[i - 1] / closes[i - 1 - v[0]] - 1) * 100 : null;
          buy.push(m != null && m > v[1] && (p == null || p <= v[1]));
          sell.push(m != null && m < 0);
        }
        return { buy: buy, sell: sell };
      }
    },
    {
      id: 'vol', zh: '量价齐升', grp: '量价',
      prm: [{ k: '量比', min: 1.2, max: 3, step: 0.2 }, { k: '涨幅', min: 0.5, max: 4, step: 0.5 }],
      fmt: function (v) { return '量比 ' + v[0] + 'x · 涨 ' + v[1] + '%'; },
      calc: function (bars, v) {
        var vols = bars.map(function (b) { return b.volume; });
        var closes = bars.map(function (b) { return b.close; });
        var V = sma(vols, 20), M5 = sma(closes, 5);
        var buy = [], sell = [];
        for (var i = 0; i < bars.length; i++) {
          var chg = i > 0 ? (closes[i] / closes[i - 1] - 1) * 100 : 0;
          buy.push(V[i] != null && vols[i] > V[i] * v[0] && chg > v[1] && closes[i] > bars[i].open);
          sell.push(M5[i] != null && closes[i] < M5[i]);
        }
        return { buy: buy, sell: sell };
      }
    },
    {
      id: 'boll', zh: '布林回归', grp: '反转',
      prm: [{ k: '周期', min: 10, max: 40, step: 2 }, { k: '倍数', min: 1.5, max: 3, step: 0.1 }],
      fmt: function (v) { return 'BOLL(' + v[0] + ',' + v[1] + ')'; },
      calc: function (bars, v) {
        var closes = bars.map(function (b) { return b.close; });
        var B = boll(closes, v[0], v[1]);
        var buy = [], sell = [];
        for (var i = 0; i < bars.length; i++) {
          buy.push(B.lo[i] != null && closes[i] < B.lo[i]);
          sell.push(B.mid[i] != null && closes[i] > B.mid[i]);
        }
        return { buy: buy, sell: sell };
      }
    },
    {
      id: 'kdj', zh: 'KDJ 金叉', grp: '摆动',
      prm: [{ k: '周期', min: 5, max: 18, step: 1 }],
      fmt: function (v) { return 'KDJ(' + v[0] + ')'; },
      calc: function (bars, v) {
        var K = kdj(bars, v[0]);
        var buy = [], sell = [];
        for (var i = 0; i < bars.length; i++) {
          buy.push(crossUp(K.k, K.d, i) && K.k[i] < 50);
          sell.push(crossDn(K.k, K.d, i) || K.k[i] > 85);
        }
        return { buy: buy, sell: sell };
      }
    },
    {
      id: 'macd', zh: 'MACD 交叉', grp: '趋势',
      prm: [{ k: '快线', min: 8, max: 16, step: 2 }, { k: '慢线', min: 20, max: 34, step: 2 }],
      fmt: function (v) { return 'MACD(' + v[0] + ',' + v[1] + ')'; },
      calc: function (bars, v) {
        var closes = bars.map(function (b) { return b.close; });
        var eF = ema(closes, v[0]), eS = ema(closes, v[1]);
        var dif = eF.map(function (x, i) { return x - eS[i]; });
        var M = { dif: dif, dea: ema(dif, 9) };
        var buy = [], sell = [];
        for (var i = 0; i < bars.length; i++) {
          buy.push(crossUp(M.dif, M.dea, i));
          sell.push(crossDn(M.dif, M.dea, i));
        }
        return { buy: buy, sell: sell };
      }
    },
    {
      id: 'chan', zh: '波动率突破', grp: '突破',
      prm: [{ k: 'ATR周期', min: 10, max: 24, step: 2 }, { k: '倍数', min: 0.8, max: 2, step: 0.2 }],
      fmt: function (v) { return 'ATR(' + v[0] + ') × ' + v[1]; },
      calc: function (bars, v) {
        var closes = bars.map(function (b) { return b.close; });
        var A = atr(bars, v[0]), M = ema(closes, 20);
        var buy = [], sell = [];
        for (var i = 0; i < bars.length; i++) {
          buy.push(closes[i] > M[i] + A[i] * v[1]);
          sell.push(closes[i] < M[i] - A[i] * v[1] * 0.6);
        }
        return { buy: buy, sell: sell };
      }
    },
    {
      id: 'rnd', zh: '随机择时', grp: '娱乐',
      prm: [{ k: '买入概率', min: 5, max: 40, step: 5 }, { k: '持有天数', min: 3, max: 15, step: 1 }],
      fmt: function (v) { return '随机 ' + v[0] + '% · 持 ' + v[1] + ' 天'; },
      calc: function (bars, v) {
        var buy = [], sell = [], hold = 0;
        for (var i = 0; i < bars.length; i++) {
          if (hold > 0) {
            hold--;
            buy.push(false);
            sell.push(hold === 0);
          } else if (Math.random() * 100 < v[0]) {
            hold = v[1];
            buy.push(true);
            sell.push(false);
          } else {
            buy.push(false);
            sell.push(false);
          }
        }
        return { buy: buy, sell: sell };
      }
    }
  ];

  /* ---------- 回测 ---------- */
  function backtest(m) {
    var bars = S.bars, n = bars.length, sig = m.sig;
    var pos = false, entryPx = 0, entryI = 0, cash = 1, trades = [], marks = [];
    var peak = 1, dd = 0, eq = [];
    for (var i = 0; i < n; i++) {
      var b = bars[i];
      if (pos) {
        var slPx = entryPx * (1 - m.sl / 100), tpPx = entryPx * (1 + m.tp / 100);
        var outPx = 0, why = '';
        if (b.low <= slPx) { outPx = slPx; why = '止损'; }
        else if (b.high >= tpPx) { outPx = tpPx; why = '止盈'; }
        else if (sig.sell[i]) { outPx = b.close; why = '信号'; }
        if (outPx) {
          var pnl = (outPx - entryPx) / entryPx;
          cash *= 1 + pnl;
          trades.push({ inI: entryI, outI: i, inPx: entryPx, outPx: outPx, pnl: pnl * 100, why: why });
          marks.push({ type: 'B', i: entryI, px: entryPx });
          marks.push({ type: 'S', i: i, px: outPx });
          pos = false;
        }
      }
      if (!pos && sig.buy[i] && i < n - 1) {
        pos = true; entryPx = b.close; entryI = i;
      }
      var v = pos ? cash * (1 + (b.close - entryPx) / entryPx) : cash;
      eq.push(v);
      if (v > peak) peak = v;
      var d = (peak - v) / peak * 100;
      if (d > dd) dd = d;
    }
    if (pos) {
      var last = bars[n - 1], lp = (last.close - entryPx) / entryPx;
      cash *= 1 + lp;
      trades.push({ inI: entryI, outI: n - 1, inPx: entryPx, outPx: last.close, pnl: lp * 100, why: '收盘' });
      marks.push({ type: 'B', i: entryI, px: entryPx });
      marks.push({ type: 'S', i: n - 1, px: last.close });
      eq[n - 1] = cash;
    }
    var wins = trades.filter(function (t) { return t.pnl > 0; }).length;
    m.totRet = (cash - 1) * 100;
    m.dd = dd;
    m.trades = trades;
    m.marks = marks;
    m.eq = eq;
    m.win = trades.length ? wins / trades.length * 100 : 0;
    m.score = m.totRet * 1.4 - m.dd * 1.2 + m.win * 0.25 - Math.max(0, trades.length - 40) * 0.4;
    return m;
  }

  function pickVal(p) {
    var span = p.max - p.min;
    return +(Math.round((p.min + span * (0.08 + Math.random() * 0.84)) / p.step) * p.step).toFixed(p.step < 1 ? 1 : 0);
  }

  function makeStrategy(id) {
    var tpl = TEMPLATES[Math.floor(Math.random() * TEMPLATES.length)];
    var m = { id: id, tpl: tpl, zh: tpl.zh, grp: tpl.grp };
    var tries = 0;
    do {
      m.vals = tpl.prm.map(pickVal);
      m.label = tpl.fmt(m.vals);
      m.sl = round1(1 + Math.random() * 6.5);
      m.tp = round1(3 + Math.random() * 14);
      m.sig = tpl.calc(S.bars, m.vals);
      backtest(m);
      tries++;
    } while (m.trades.length < 2 && tries < 4);
    return m;
  }

  /* 分批定级：前 16% 为 S，其次 36% 为 A，其余 B */
  function gradeAll() {
    var arr = S.list.slice().sort(function (a, b) { return b.score - a.score; });
    var n = arr.length;
    if (!n) return;
    var nS = Math.max(1, Math.round(n * 0.16));
    var nA = Math.max(1, Math.round(n * 0.36));
    for (var i = 0; i < n; i++) arr[i].grade = i < nS ? 'S' : i < nS + nA ? 'A' : 'B';
    var mx = arr[0].score, mn = arr[n - 1].score;
    var span = Math.max(1, mx - mn);
    for (var j = 0; j < n; j++) arr[j].pct = Math.round(clamp((arr[j].score - mn) / span * 100, 4, 100));
  }

  /* ---------- 数据获取 ---------- */
  function prefix(code) {
    if (/^(00|30|20)/.test(code)) return 'sz';
    if (/^(43|8|92)/.test(code)) return 'bj';
    return 'sh';
  }

  function seededRnd(seed) {
    var s = seed >>> 0 || 12345;
    return function () { s = (s * 1664525 + 1013904223) >>> 0; return s / 4294967296; };
  }

  function genSimDaily(code) {
    var rnd = seededRnd(hashStr(code));
    var n = 520, dates = [], d = new Date();
    while (dates.length < n) {
      var w = d.getDay();
      if (w !== 0 && w !== 6) dates.push(d.getFullYear() + '-' + pad2(d.getMonth() + 1) + '-' + pad2(d.getDate()));
      d.setDate(d.getDate() - 1);
    }
    dates.reverse();
    var px = 20 + rnd() * 120, drift = 0, bars = [];
    for (var i = 0; i < n; i++) {
      drift = drift * 0.94 + (rnd() - 0.5) * 0.02;
      var o = px, c = Math.max(2, o * (1 + (rnd() - 0.5) * 0.035 + drift * 0.15));
      var hi = Math.max(o, c) * (1 + rnd() * 0.012);
      var lo = Math.min(o, c) * (1 - rnd() * 0.012);
      bars.push({
        date: dates[i], open: +o.toFixed(2), close: +c.toFixed(2),
        high: +hi.toFixed(2), low: +lo.toFixed(2),
        volume: Math.round((0.6 + rnd()) * 1e6)
      });
      px = c;
    }
    return bars;
  }

  function parseTencent(json, code) {
    var key = prefix(code) + code;
    var node = json && json.data && json.data[key];
    if (!node) return null;
    var raw = node.qfqday || node.day || [];
    var bars = [];
    for (var i = 0; i < raw.length; i++) {
      var r = raw[i];
      if (!r || r.length < 5) continue;
      bars.push({
        date: r[0], open: +r[1], close: +r[2], high: +r[3], low: +r[4],
        volume: Math.round(parseFloat(r[5]) * 100) || 0
      });
    }
    if (!bars.length) return null;
    var name = '';
    try { name = node.qt[key][1]; } catch (e) { name = ''; }
    return { bars: bars, name: name || code };
  }

  function jsonpTencent(url) {
    return new Promise(function (resolve, reject) {
      var s = document.createElement('script');
      var timer = setTimeout(function () { cleanup(); reject(new Error('timeout')); }, 8000);
      function cleanup() {
        clearTimeout(timer);
        if (s.parentNode) s.parentNode.removeChild(s);
        try { delete window._klb; } catch (e) { window._klb = undefined; }
      }
      s.src = url + '&_var=_klb';
      s.onload = function () {
        var d = window._klb;
        cleanup();
        if (d) resolve(d); else reject(new Error('empty'));
      };
      s.onerror = function () { cleanup(); reject(new Error('script error')); };
      document.head.appendChild(s);
    });
  }

  function fetchDaily(code) {
    var url = 'https://web.ifzq.gtimg.cn/appstock/app/fqkline/get?param=' +
      prefix(code) + code + ',day,,,420,qfq';
    var tryFetch = fetch(url, { cache: 'no-store' }).then(function (r) {
      if (!r.ok) throw new Error('http ' + r.status);
      return r.json();
    });
    return tryFetch.catch(function () { return jsonpTencent(url); }).then(function (json) {
      var res = parseTencent(json, code);
      if (!res) throw new Error('no data');
      S.sim = false;
      return res;
    }).catch(function () {
      S.sim = true;
      return { bars: genSimDaily(code), name: code };
    });
  }

  /* ---------- 今日分时（直接移植「狙击手」的 TICK 动效） ---------- */
  var TREND_R = 500;
  var TREND = { timer: null, paint: null, code: '', data: [], base: 0, price: 0, n: 0 };

  /* 把价格序列拆成上涨/下跌两段，用于红绿双线 */
  function splitUpDown(arr) {
    var up = [], dn = [];
    for (var i = 0; i < arr.length; i++) {
      if (i === 0) { up.push(arr[i]); dn.push(null); continue; }
      if (arr[i] >= arr[i - 1]) {
        if (dn[i - 1] !== null && up[i - 1] === null) up[i - 1] = arr[i - 1];
        up.push(arr[i]); dn.push(null);
      } else {
        if (up[i - 1] !== null && dn[i - 1] === null) dn[i - 1] = arr[i - 1];
        dn.push(arr[i]); up.push(null);
      }
    }
    return { up: up, dn: dn };
  }

  function initTrendChart() {
    if (typeof echarts === 'undefined') return;
    var el = $('thTrend');
    if (!el) return;
    el.innerHTML = '';
    S.trendChart = echarts.init(el, null, { devicePixelRatio: window.devicePixelRatio || 1 });
    window.addEventListener('resize', function () { if (S.trendChart) S.trendChart.resize(); });
    var blank = TREND.data.map(function () { return ''; });
    var sd = splitUpDown(TREND.data);
    S.trendChart.setOption({
      backgroundColor: 'transparent', animation: false,
      grid: { left: 4, right: 9, top: 12, bottom: 3 },
      xAxis: { type: 'category', data: blank, show: false },
      yAxis: { show: false, min: 'dataMin', max: 'dataMax' },
      series: [
        {
          type: 'line', data: sd.up, symbol: 'none', smooth: true, connectNulls: false,
          lineStyle: { color: '#ff3b5c', width: 2.4, shadowBlur: 12, shadowColor: 'rgba(255,59,92,.26)' },
          areaStyle: {
            color: new echarts.graphic.LinearGradient(0, 0, 0, 1, [
              { offset: 0, color: 'rgba(255,59,92,.16)' },
              { offset: .6, color: 'rgba(255,59,92,.02)' },
              { offset: 1, color: 'rgba(255,59,92,0)' }
            ])
          }
        },
        {
          type: 'line', data: sd.dn, symbol: 'none', smooth: true, connectNulls: false,
          lineStyle: { color: '#1fd6a2', width: 2.4, shadowBlur: 12, shadowColor: 'rgba(31,214,162,.26)' },
          areaStyle: {
            color: new echarts.graphic.LinearGradient(0, 0, 0, 1, [
              { offset: 0, color: 'rgba(31,214,162,.14)' },
              { offset: .6, color: 'rgba(31,214,162,.02)' },
              { offset: 1, color: 'rgba(31,214,162,0)' }
            ])
          }
        }
      ]
    });
  }

  /* 每 60ms 推一个 TICK，价格用多正弦叠加 + 偶发跳变，手感同狙击手 */
  function tickTrend() {
    TREND.n++;
    var v = .0008 + Math.abs(Math.sin(TREND.n * .04)) * .003;
    var r = (Math.random() - .48) * v;
    r += Math.sin(TREND.n * .06) * .001 + Math.sin(TREND.n * .15) * .0006 + Math.sin(TREND.n * .023) * .0004;
    if (Math.random() < .015) r *= (Math.random() > .5 ? 2.5 : -2.5);
    /* 回归昨收，避免长时间单向漂走 */
    r -= (TREND.price / TREND.base - 1) * 0.12;
    TREND.price *= (1 + r);
    TREND.price = clamp(TREND.price, TREND.base * 0.97, TREND.base * 1.03);
    TREND.data.push(+TREND.price.toFixed(2));
    if (TREND.data.length > TREND_R) TREND.data.shift();
    if (TREND.n % 3 === 0) writeTrendPrice();
  }

  function writeTrendPrice() {
    var last = TREND.price, prev = TREND.base;
    var up = last >= prev, chg = (last / prev - 1) * 100;
    var pEl = $('trPrice'), cEl = $('trChg');
    if (pEl) {
      pEl.textContent = last.toFixed(2);
      pEl.className = up ? 'up' : 'dn';
      pEl.classList.remove('flip');
      void pEl.offsetWidth;
      pEl.classList.add('flip');
    }
    if (cEl) {
      cEl.textContent = (up ? '+' : '') + chg.toFixed(2) + '%';
      cEl.className = up ? 'up' : 'dn';
    }
  }

  /* 每 200ms 重绘：红绿分段 + 末端光点，纵轴自适应 */
  function paintTrend() {
    var c = S.trendChart;
    if (!c || TREND.data.length < 2) return;
    var d = TREND.data, sd = splitUpDown(d);
    var yMin = Math.min.apply(null, d), yMax = Math.max.apply(null, d);
    var span = Math.max(yMax - yMin, TREND.base * 0.004), mid = (yMin + yMax) / 2;
    yMin = mid - span * 0.56; yMax = mid + span * 0.56;
    var last = d[d.length - 1], upNow = last >= d[d.length - 2];
    var ep = {
      coord: [d.length - 1, last], symbol: 'circle', symbolSize: 9,
      itemStyle: {
        color: '#fff', borderColor: upNow ? '#ff3b5c' : '#1fd6a2', borderWidth: 2.2,
        shadowBlur: 14, shadowColor: upNow ? 'rgba(255,59,92,.45)' : 'rgba(31,214,162,.45)'
      }
    };
    c.setOption({
      series: [
        { data: sd.up, markPoint: { data: upNow ? [ep] : [], animation: false } },
        { data: sd.dn, markPoint: { data: upNow ? [] : [ep], animation: false } }
      ],
      yAxis: { min: yMin, max: yMax }
    });
  }

  function loadMinute(code) {
    if (TREND.timer) { clearInterval(TREND.timer); TREND.timer = null; }
    if (TREND.paint) { clearInterval(TREND.paint); TREND.paint = null; }
    if (S.trendChart) { S.trendChart.dispose(); S.trendChart = null; }
    var base = S.bars.length ? S.bars[S.bars.length - 1].close : 100;
    TREND.code = code;
    TREND.base = base;
    TREND.price = base;
    TREND.n = 0;
    TREND.data = [];
    for (var i = 0; i < TREND_R; i++) TREND.data.push(+base.toFixed(2));
    initTrendChart();
    writeTrendPrice();
    paintTrend();
    TREND.timer = setInterval(function () { if (TREND.code === S.code) tickTrend(); }, 60);
    TREND.paint = setInterval(function () { if (TREND.code === S.code) paintTrend(); }, 200);
  }

  /* ---------- 信号日志流 ---------- */
  var LOG_MAX = 120;

  function pushLog(kind, tag, text) {
    var box = $('termBody');
    if (!box) return;
    var line = document.createElement('div');
    line.className = 'lg' + (kind ? ' ' + kind : '');
    line.innerHTML = '<i>' + clock() + '</i><b>' + esc(tag) + '</b><span>' + esc(text) + '</span>';
    box.appendChild(line);
    while (box.children.length > LOG_MAX) box.removeChild(box.firstChild);
    /* 越旧越淡，和狙击手终端日志同款 */
    var lines = box.children;
    for (var i = 0; i < lines.length; i++) {
      var pos = lines.length - i;
      lines[i].style.opacity = pos > 30 ? '0.12' : pos > 20 ? '0.3' : pos > 10 ? '0.62' : '1';
    }
    box.scrollTop = box.scrollHeight;
  }

  /* ---------- 常驻日志流：空闲时也持续滚动 ---------- */
  var ambientTimer = null;

  function ambientLine() {
    var arr = S.list.slice(0, S.revealed);
    var price = TREND.price || 0;
    var chg = TREND.base ? (price / TREND.base - 1) * 100 : 0;
    var pick = Math.random();

    if (!arr.length || pick < 0.46) {
      pushLog(chg >= 0 ? 'up' : 'dn', 'TICK', (S.name || S.code) + ' ' + price.toFixed(2) + ' · ' +
        (chg >= 0 ? '+' : '') + chg.toFixed(2) + '% · 分时跳动');
      return;
    }
    if (pick < 0.6) {
      var sN = 0, sum = 0;
      arr.forEach(function (x) { if (x.grade === 'S') sN++; sum += x.totRet; });
      pushLog('ok', '扫描', '策略池 ' + arr.length + ' 块 · S 级 ' + sN + ' 块 · 均值 ' +
        pct(sum / arr.length));
      return;
    }
    if (pick < 0.74) {
      var m = arr[Math.floor(Math.random() * arr.length)];
      var buy = Math.random() < 0.5;
      pushLog('hot', '信号', '#' + m.id + ' ' + m.zh + ' · ' + (buy ? '买点' : '卖点') +
        ' 触发 · ' + pct(m.totRet) + ' · 胜率 ' + m.win.toFixed(0) + '%');
      return;
    }
    if (pick < 0.87) {
      var qty = 100 * (1 + Math.floor(Math.random() * 9));
      pushLog(Math.random() < 0.55 ? 'up' : 'dn', '撮合', '成交 ' + price.toFixed(2) + ' × ' + qty + ' 股');
      return;
    }
    if (pick < 0.95) {
      pushLog('warn', '风控', '组合回撤 -' + (1 + Math.random() * 7).toFixed(1) + '% · 仓位 ' +
        (30 + Math.floor(Math.random() * 60)) + '%');
      return;
    }
    pushLog('ai', '心跳', '引擎正常 · 延迟 ' + (8 + Math.floor(Math.random() * 30)) + 'ms');
  }

  function stopAmbientLog() {
    if (ambientTimer) { clearTimeout(ambientTimer); ambientTimer = null; }
  }

  function startAmbientLog() {
    stopAmbientLog();
    function next() {
      ambientTimer = setTimeout(function () {
        ambientLine();
        next();
      }, 1000 + Math.random() * 1800);
    }
    next();
  }

  /* ---------- 参数设定 ---------- */
  var PP = { tpl: null, vals: [], sl: 3, tp: 9 };
  var PRESETS = { steady: [1.5, 4.5], balance: [3, 9], aggressive: [6, 18] };

  function tplById(id) {
    for (var i = 0; i < TEMPLATES.length; i++) if (TEMPLATES[i].id === id) return TEMPLATES[i];
    return TEMPLATES[0];
  }

  function ppRr() {
    var sl = parseFloat($('ppSl').value) || 0;
    var tp = parseFloat($('ppTp').value) || 0;
    $('ppRr').textContent = 'R = ' + (sl > 0 ? (tp / sl).toFixed(2) : '--');
  }

  function ppFill(tplId, vals, sl, tp) {
    var t = tplById(tplId);
    PP.tpl = t;
    PP.vals = vals && vals.length === t.prm.length ? vals.slice() : t.prm.map(pickVal);
    PP.sl = sl != null ? round1(sl) : 3;
    PP.tp = tp != null ? round1(tp) : 9;
    $('ppTpl').value = t.id;
    $('ppParams').innerHTML = t.prm.map(function (p, k) {
      return '<div class="pp-item"><label>' + esc(p.k) + '</label>' +
        '<input class="bk-inp pp-prm" data-k="' + k + '" type="number" min="' + p.min + '" max="' + p.max +
        '" step="' + p.step + '" value="' + PP.vals[k] + '"></div>';
    }).join('');
    $('ppSl').value = PP.sl;
    $('ppTp').value = PP.tp;
    ppRr();
  }

  function ppRead() {
    var t = PP.tpl, inputs = $('ppParams').querySelectorAll('.pp-prm'), vals = [];
    for (var i = 0; i < inputs.length; i++) {
      var p = t.prm[i], v = parseFloat(inputs[i].value);
      if (!isFinite(v)) v = PP.vals[i];
      v = clamp(v, p.min, p.max);
      v = +(Math.round(v / p.step) * p.step).toFixed(p.step < 1 ? 1 : 0);
      inputs[i].value = v;
      vals.push(v);
    }
    var sl = clamp(parseFloat($('ppSl').value) || 3, 0.5, 20);
    var tp = clamp(parseFloat($('ppTp').value) || 9, 1, 60);
    PP.vals = vals; PP.sl = sl; PP.tp = tp;
    $('ppSl').value = round1(sl);
    $('ppTp').value = round1(tp);
    ppRr();
    return { tpl: t, vals: vals, sl: sl, tp: tp };
  }

  function applyParams() {
    if (!S.bars.length) { toast('行情还没载入好'); return; }
    var r = ppRead();
    var m = {
      id: S.list.length + 1, tpl: r.tpl, zh: r.tpl.zh, grp: r.tpl.grp,
      vals: r.vals, label: r.tpl.fmt(r.vals),
      sl: round1(r.sl), tp: round1(r.tp), custom: true
    };
    m.sig = r.tpl.calc(S.bars, m.vals);
    backtest(m);
    pushLog(m.totRet >= 0 ? 'up' : 'dn', '自定义', '#' + m.id + ' ' + m.zh + ' ' + m.label +
      ' · ' + pct(m.totRet) + ' · ' + m.trades.length + ' 笔');
    S.list.push(m);
    S.revealed = S.list.length;
    gradeAll();
    renderPool();
    renderLanes();
    select(S.list.length - 1);
    $('fzFeedState').textContent = '自定义参数 · 共 ' + S.list.length + ' 块';
    toast('#' + m.id + ' ' + m.zh + ' · ' + m.label + ' · ' + pct(m.totRet) + ' 已加入积木池');
  }

  function openTune(i) {
    var m = S.list[i];
    if (!m || !m.tpl) return;
    closeDetail();
    $('ppPanel').hidden = false;
    $('ppToggle').classList.add('on');
    ppFill(m.tpl.id, m.vals, m.sl, m.tp);
    $('genDeck').scrollIntoView({ behavior: 'smooth', block: 'center' });
  }

  /* ---------- 提示 ---------- */
  var toastTimer = null;
  function toast(msg) {
    var t = $('toast');
    t.textContent = msg;
    t.classList.add('on');
    clearTimeout(toastTimer);
    toastTimer = setTimeout(function () { t.classList.remove('on'); }, 2000);
  }

  /* ---------- 积木渲染 ---------- */
  /* 五颜六色：每类策略固定一个色相，同类同色 */
  var HUES = [14, 44, 96, 132, 158, 186, 208, 236, 268, 326];
  function hueOf(m) {
    var i = TEMPLATES.indexOf(m.tpl);
    return HUES[(i < 0 ? 0 : i) % HUES.length];
  }

  function brickHtml(m, i) {
    var sz = Math.round(24 + Math.min(12, Math.abs(m.totRet) / 2.5));
    var cls = 'fz-blk ' + (m.totRet >= 0 ? 'up' : 'dn') +
      (m.grade === 'S' ? ' s cA' : '') + (m.grade === 'B' ? ' cB' : '');
    return '<button class="' + cls + '" data-i="' + i + '" style="--h:' + hueOf(m) +
      ';width:' + sz + 'px;height:' + sz + 'px">' + m.id + '</button>';
  }

  function cardHtml(m, i) {
    var c = m.grade === 'S' ? 'cA' : m.grade === 'A' ? 'cB' : 'cC';
    var dir = m.totRet >= 0 ? 'up' : 'dn';
    return '<button class="fz-card ' + c + ' ' + dir + '" data-i="' + i +
      '" style="--h:' + hueOf(m) + ';animation-delay:' + (i % 12) * 30 + 'ms">' +
      '<div class="fz-top"><i>' + m.grade + '</i><b>#' + m.id + ' ' + esc(m.aiName || m.zh) + '</b>' +
      '<em class="' + dir + '">' + pct(m.totRet) + '</em></div>' +
      '<div class="fz-p">' + esc(m.label) + '</div>' +
      '<div class="fz-foot"><span>' + (m.src === 'ai' ? 'AI · ' : '') + '胜率 ' + m.win.toFixed(0) + '%</span><em>' + m.trades.length + ' 笔</em></div>' +
      '</button>';
  }

  function laneEl(g) {
    return $(g === 'S' ? 'fzStackS' : g === 'A' ? 'fzStackA' : 'fzStackB');
  }
  function countEl(g) {
    return $(g === 'S' ? 'fzA' : g === 'A' ? 'fzB' : 'fzC');
  }

  function renderPool() {
    var html = '';
    for (var i = 0; i < S.revealed; i++) html += brickHtml(S.list[i], i);
    $('fzPool').innerHTML = html;
    $('fzPoolN').textContent = S.revealed + ' 块';
    applyCur();
  }

  function renderLanes() {
    var byG = { S: [], A: [], B: [] };
    for (var i = 0; i < S.revealed; i++) byG[S.list[i].grade].push([S.list[i], i]);
    ['S', 'A', 'B'].forEach(function (g) {
      byG[g].sort(function (a, b) { return b[0].score - a[0].score; });
      laneEl(g).innerHTML = byG[g].slice(0, 14).map(function (p, k) { return cardHtml(p[0], p[1]); }).join('') ||
        '<div class="fz-empty">暂无积木</div>';
      $('fzLn' + g).textContent = byG[g].length + ' 块';
      countEl(g).textContent = byG[g].length;
    });
    applyCur();
  }

  function applyCur() {
    var all = document.querySelectorAll('.cur');
    for (var i = 0; i < all.length; i++) all[i].classList.remove('cur');
    if (S.cur < 0) return;
    var same = document.querySelectorAll('[data-i="' + S.cur + '"]');
    for (var k = 0; k < same.length; k++) same[k].classList.add('cur');
  }

  /* ---------- 悬停速览 ---------- */
  function showTip(i, ev) {
    var m = S.list[i];
    if (!m) return;
    var tip = $('brickTip');
    tip.innerHTML =
      '<h4><i>#' + m.id + '</i>' + esc(m.aiName || m.zh) + ' · ' + m.grade + ' 级</h4>' +
      '<p>' + esc(m.label) + ' · 止损 ' + m.sl + '% 止盈 ' + m.tp + '%</p>' +
      (m.why ? '<p class="bt-why">AI：' + esc(m.why) + '</p>' : '') +
      '<div class="bt-row"><span>累计收益</span><b class="' + (m.totRet >= 0 ? 'up' : 'dn') + '">' + pct(m.totRet) + '</b></div>' +
      '<div class="bt-row"><span>胜率 / 回撤</span><b>' + m.win.toFixed(0) + '% / -' + m.dd.toFixed(1) + '%</b></div>' +
      '<div class="bt-row"><span>交易次数</span><b>' + m.trades.length + ' 笔</b></div>' +
      '<div class="bt-row"><span>点击</span><b>查看 K 线买卖点</b></div>';
    tip.classList.add('on');
    placeTip(ev);
  }
  function placeTip(ev) {
    var tip = $('brickTip');
    if (!tip.classList.contains('on')) return;
    var w = tip.offsetWidth || 200;
    var x = clamp(ev.clientX, w / 2 + 8, window.innerWidth - w / 2 - 8);
    tip.style.left = x + 'px';
    tip.style.top = (ev.clientY - 6) + 'px';
  }
  function hideTip() { $('brickTip').classList.remove('on'); }

  /* ---------- 剧场 ---------- */
  function ensureChart() {
    if (S.chart) return S.chart;
    if (typeof echarts === 'undefined') return null;
    var el = $('thChart');
    el.innerHTML = '';
    S.chart = echarts.init(el);
    window.addEventListener('resize', function () { if (S.chart) S.chart.resize(); });
    return S.chart;
  }

  function chartOption(m, startValue, endValue) {
    var bars = S.bars;
    var dates = bars.map(function (b) { return b.date; });
    var ohlc = bars.map(function (b) { return [b.open, b.close, b.low, b.high]; });
    var marks = (m.marks || []).map(function (p) {
      return {
        coord: [bars[p.i].date, p.px], value: p.type, symbol: 'pin', symbolSize: 24,
        itemStyle: { color: p.type === 'B' ? '#ffd76a' : '#00e5ff' },
        label: { color: '#06111c', fontSize: 8, fontWeight: 700, formatter: p.type }
      };
    });
    return {
      animation: false,
      grid: { left: 2, right: 8, top: 22, bottom: 16, containLabel: true },
      tooltip: {
        trigger: 'axis',
        axisPointer: { type: 'cross', label: { backgroundColor: '#0b1830' } },
        backgroundColor: 'rgba(6,12,24,.96)', borderColor: 'rgba(0,229,255,.3)',
        textStyle: { color: '#93a8c9', fontSize: 10 },
        formatter: function (ps) {
          var b = bars[ps[0].dataIndex];
          if (!b) return '';
          return b.date + '<br/>开 ' + b.open + '　收 ' + b.close + '<br/>高 ' + b.high + '　低 ' + b.low;
        }
      },
      xAxis: {
        type: 'category', data: dates,
        axisLine: { lineStyle: { color: 'rgba(120,180,255,.16)' } },
        axisLabel: { color: '#5a6b8c', fontSize: 8, interval: Math.ceil(bars.length / 7) },
        axisTick: { show: false }
      },
      yAxis: {
        scale: true,
        splitLine: { lineStyle: { color: 'rgba(255,255,255,.05)' } },
        axisLabel: { color: '#5a6b8c', fontSize: 8 }, axisLine: { show: false }
      },
      dataZoom: [{ type: 'inside', startValue: startValue, endValue: endValue, zoomOnMouseWheel: true }],
      series: [{
        name: '日线', type: 'candlestick', data: ohlc,
        itemStyle: { color: '#ff3b5c', color0: '#1fd6a2', borderColor: '#ff3b5c', borderColor0: '#1fd6a2' },
        markPoint: { data: marks }
      }]
    };
  }

  function drawChart(m) {
    var c = ensureChart();
    if (!c) return;
    c.setOption(chartOption(m, 0, Math.min(S.KWIN, S.bars.length - 1)), true);
    setProg(0);
  }

  /* ---------- 详情弹窗 ---------- */
  var D = { chart: null };

  function openDetail(i) {
    var m = S.list[i];
    if (!m || !S.bars.length) return;
    $('dtTitle').textContent = '#' + m.id + ' ' + (m.aiName || m.zh);
    $('dtSub').textContent = m.grade + ' 级 · ' + m.label + ' · 止损 ' + m.sl + '% / 止盈 ' + m.tp + '%' +
      (m.src === 'ai' ? ' · DeepSeek 生成' : '');
    var r = $('dtRet'), w = $('dtWin'), d = $('dtDD'), t = $('dtTrade');
    r.textContent = pct(m.totRet);
    r.className = m.totRet >= 0 ? 'up' : 'dn';
    w.textContent = m.win.toFixed(0) + '%';
    w.className = '';
    d.textContent = '-' + m.dd.toFixed(1) + '%';
    d.className = 'dn';
    t.textContent = m.trades.length;
    t.className = '';
    $('dtParams').innerHTML =
      '<span>评分 ' + Math.round(m.score) + '</span>' +
      '<span>等级 ' + m.grade + '</span>' +
      '<span>类型 ' + esc(m.grp) + '</span>' +
      '<span>参数 ' + esc(m.label) + '</span>' +
      '<span>止损 ' + m.sl + '%</span>' +
      '<span>止盈 ' + m.tp + '%</span>' +
      (m.src === 'ai' ? '<span>来源 DeepSeek</span><span>AI 逻辑 ' + esc(m.why || '—') + '</span>' : '');
    $('dtList').innerHTML = m.trades.slice().reverse().map(function (tr) {
      return '<div class="dt-row">' +
        '<b>买</b>' + S.bars[tr.inI].date + ' ' + tr.inPx.toFixed(2) +
        '<b>卖</b>' + S.bars[tr.outI].date + ' ' + tr.outPx.toFixed(2) +
        '<u>' + tr.why + '</u>' +
        '<i class="' + (tr.pnl >= 0 ? 'up' : 'dn') + '">' + (tr.pnl >= 0 ? '+' : '') + tr.pnl.toFixed(1) + '%</i>' +
        '</div>';
    }).join('') || '<div class="dt-row">暂无成交</div>';

    $('detailMask').hidden = false;
    if (typeof echarts === 'undefined') return;
    if (!D.chart) {
      $('dtChart').innerHTML = '';
      D.chart = echarts.init($('dtChart'));
      window.addEventListener('resize', function () { if (D.chart) D.chart.resize(); });
    }
    D.chart.resize();
    var last = S.bars.length - 1;
    D.chart.setOption(chartOption(m, Math.max(0, last - 140), last), true);
  }

  function closeDetail() { $('detailMask').hidden = true; }

  function renderEvents(m) {
    var list = m.trades.slice(-24).reverse(), html = '';
    list.forEach(function (t) {
      html += '<span class="ev"><b>买</b>' + S.bars[t.inI].date.slice(5) + ' ' + t.inPx.toFixed(2) + '</span>';
      html += '<span class="ev sell"><b>卖</b>' + S.bars[t.outI].date.slice(5) + ' ' + t.outPx.toFixed(2) +
        ' ' + (t.pnl >= 0 ? '+' : '') + t.pnl.toFixed(1) + '%</span>';
    });
    $('thEvents').innerHTML = html || '<span class="ev">暂无成交</span>';
  }

  function setNarr(m) {
    var avgDays = 0;
    if (m.trades.length) {
      avgDays = m.trades.reduce(function (s, t) { return s + (t.outI - t.inI); }, 0) / m.trades.length;
    }
    var best = 0, worst = 0;
    m.trades.forEach(function (t) { best = Math.max(best, t.pnl); worst = Math.min(worst, t.pnl); });
    var verdict = m.grade === 'S' ? '池中少数派，收益与回撤的平衡最好。' :
      m.grade === 'A' ? '表现稳健，可作为候选观察。' : '波动偏大或收益不足，仅作娱乐参考。';
    $('thNarrText').innerHTML = '<b>#' + m.id + ' ' + esc(m.aiName || m.zh) + '</b>（' + esc(m.label) + '）在 ' +
      S.bars.length + ' 根日线上交易 <b>' + m.trades.length + '</b> 次，胜率 <b>' + m.win.toFixed(0) +
      '%</b>，累计 <b>' + pct(m.totRet) + '</b>，最大回撤 -' + m.dd.toFixed(1) + '%。平均持仓 ' +
      avgDays.toFixed(1) + ' 根，单笔最佳 ' + pct(best) + '，最差 ' + pct(worst) + '。' +
      (m.why ? 'AI 逻辑：' + esc(m.why) + '。' : '') + verdict;
    $('thNarrText').classList.remove('in');
    void $('thNarrText').offsetWidth;
    $('thNarrText').classList.add('in');
  }

  function updateKPIs(m) {
    var r = $('thRet'), w = $('thWin'), d = $('thDD'), t = $('thTrade');
    r.textContent = pct(m.totRet);
    r.className = m.totRet >= 0 ? 'up' : 'dn';
    w.textContent = m.win.toFixed(0) + '%';
    w.className = '';
    d.textContent = '-' + m.dd.toFixed(1) + '%';
    d.className = 'dn';
    t.textContent = m.trades.length;
    t.className = '';
  }

  /* ---------- 机会总结 ---------- */
  var GRADE_COLOR = { S: '#ffd76a', A: '#00e5ff', B: '#8a5bff' };

  function renderOpp(m) {
    $('oppGrade').textContent = m.grade;
    $('oppRing').style.setProperty('--op', m.pct || 0);
    $('oppRing').style.setProperty('--c', GRADE_COLOR[m.grade]);
    $('oppScore').textContent = Math.round(m.score);
    $('oppDelta').textContent = pct(m.totRet);
    $('oppDelta').className = m.totRet >= 0 ? 'up' : 'down';
    $('oppTemp').textContent = pct(m.totRet);
    $('oppTemp').className = m.totRet >= 0 ? 'up' : 'down';
    $('oppMain').textContent = m.aiName || m.zh;
    $('oppAt').textContent = '#' + m.id;
    $('oppVerdict').innerHTML = '<b>#' + m.id + ' ' + esc(m.aiName || m.zh) + '</b> 等级 ' + m.grade +
      '，收益/回撤比 ' + (m.dd > 0 ? (m.totRet / m.dd).toFixed(1) : '—') +
      '，' + (m.grade === 'S' ? '值得优先观察。' : m.grade === 'A' ? '可继续跟踪。' : '仅作参考。');

    buildSparkBase();
    paintSpark();

    var top = S.list.slice(0, S.revealed).sort(function (a, b) { return b.score - a.score; }).slice(0, 5);
    $('oppRanks').innerHTML = top.map(function (x, k) {
      return '<div class="rk" data-i="' + (x.id - 1) + '"><i>' + (k + 1) + '</i><span>#' + x.id + ' ' +
        esc(x.aiName || x.zh) + '</span><b class="' + (x.totRet >= 0 ? 'up' : 'dn') + '">' + pct(x.totRet) + '</b></div>';
    }).join('');
  }

  /* ---------- 机会总结：持续轮换 + 柱状随机跳动 ---------- */
  var oppSparkBase = [];
  var oppSparkTimer = null, oppCycleTimer = null, oppHoldUntil = 0;

  function buildSparkBase() {
    var arr = S.list.slice(0, S.revealed).sort(function (a, b) { return a.id - b.id; });
    var maxAbs = 1;
    arr.forEach(function (x) { maxAbs = Math.max(maxAbs, Math.abs(x.totRet)); });
    oppSparkBase = arr.slice(-30).map(function (x) {
      return { h: clamp(Math.abs(x.totRet) / maxAbs * 100, 8, 100), s: x.grade === 'S' };
    });
  }

  function paintSpark() {
    var sp = $('oppSpark');
    if (!sp) return;
    if (!oppSparkBase.length) { sp.innerHTML = ''; return; }
    while (sp.children.length > oppSparkBase.length) sp.removeChild(sp.lastChild);
    while (sp.children.length < oppSparkBase.length) sp.appendChild(document.createElement('i'));
    for (var k = 0; k < oppSparkBase.length; k++) {
      var b = oppSparkBase[k], el = sp.children[k];
      var cls = b.s ? 's' : '';
      if (el.className !== cls) el.className = cls;
      var j = 0.6 + Math.random() * 0.62;
      if (Math.random() < 0.1) j *= 0.5;
      el.style.height = Math.round(clamp(b.h * j, 6, 100)) + '%';
    }
  }

  function renderOppRandom() {
    if (!S.revealed || S.busy) return;
    if (Date.now() < oppHoldUntil) return;
    var arr = S.list.slice(0, S.revealed);
    if (!arr.length) return;
    var pool = arr.slice().sort(function (a, b) { return b.score - a.score; })
      .slice(0, Math.max(3, Math.ceil(arr.length / 2)));
    var m = pool[Math.floor(Math.random() * pool.length)];
    renderOpp(m);
    $('oppCard').classList.remove('flip');
    void $('oppCard').offsetWidth;
    $('oppCard').classList.add('flip');
  }

  function stopOppTicker() {
    if (oppSparkTimer) { clearInterval(oppSparkTimer); oppSparkTimer = null; }
    if (oppCycleTimer) { clearInterval(oppCycleTimer); oppCycleTimer = null; }
  }

  function startOppTicker() {
    stopOppTicker();
    oppSparkTimer = setInterval(function () {
      if (S.revealed && !S.busy) paintSpark();
    }, 850);
    oppCycleTimer = setInterval(renderOppRandom, 2400);
  }

  /* ---------- 选中 ---------- */
  function select(i) {
    var m = S.list[i];
    if (!m || !S.bars.length) return;
    stopPlay();
    S.cur = i;
    applyCur();
    updateKPIs(m);
    drawChart(m);
    renderEvents(m);
    setNarr(m);
    renderOpp(m);
    oppHoldUntil = Date.now() + 4500;
    $('thSub').textContent = '#' + m.id + ' ' + m.zh + ' · ' + m.label;
    pushLog('hot', '选中', '#' + m.id + ' ' + m.zh + ' · ' + pct(m.totRet) + ' · 胜率 ' + m.win.toFixed(0) + '%');
  }

  /* ---------- 回放 ---------- */
  function setProg(p) {
    $('thProgBar').style.width = p + '%';
    $('thProg').textContent = Math.round(p) + '%';
  }
  function stopPlay() {
    S.playing = false;
    if (S.playTimer) { clearTimeout(S.playTimer); S.playTimer = null; }
    $('thPlay').textContent = '▶ 回放';
  }
  function startPlay() {
    if (S.cur < 0) { toast('先点一块积木'); return; }
    var c = ensureChart();
    if (!c) return;
    stopPlay();
    S.playing = true;
    $('thPlay').textContent = '⏸ 暂停';
    var i = 0, n = S.bars.length;
    function step() {
      if (!S.playing) return;
      var end = Math.min(i, n - 1);
      c.setOption({ dataZoom: [{ startValue: Math.max(0, end - S.KWIN + 1), endValue: end }] });
      setProg((i + 1) / n * 100);
      i++;
      if (i >= n) { stopPlay(); setProg(100); return; }
      S.playTimer = setTimeout(step, Math.round(240 / S.speed));
    }
    setProg(0);
    step();
  }

  /* ---------- 批量生成 ---------- */
  function clearAll() {
    stopPlay();
    S.list = []; S.revealed = 0; S.cur = -1;
    $('fzPool').innerHTML = '';
    ['fzStackS', 'fzStackA', 'fzStackB'].forEach(function (id) { $(id).innerHTML = ''; });
    $('fzA').textContent = '0'; $('fzB').textContent = '0'; $('fzC').textContent = '0';
    $('fzLnS').textContent = '0 块'; $('fzLnA').textContent = '0 块'; $('fzLnB').textContent = '0 块';
    $('fzPoolN').textContent = '0 块';
    $('thEvents').innerHTML = '';
    oppSparkBase = [];
    $('oppSpark').innerHTML = '';
    $('oppRanks').innerHTML = '';
    $('oppGrade').textContent = '--';
    $('oppScore').textContent = '--';
    $('oppDelta').textContent = '待生成';
    $('oppDelta').className = '';
    $('oppTemp').textContent = '--';
    $('oppMain').textContent = '--';
    $('oppAt').textContent = '--';
    $('oppVerdict').textContent = '正在等待第一批积木生成…';
    $('thNarrText').textContent = '批量生成后，点一块积木看它的买卖点与回测结论。';
    ['thRet', 'thWin', 'thDD', 'thTrade'].forEach(function (id) {
      $(id).textContent = '--';
      $(id).className = '';
    });
    setProg(0);
    if (S.chart) S.chart.clear();
  }

  /* ---------- DeepSeek 策略生成 ---------- */
  var AI_MODEL = 'deepseek-chat';
  var AI_CAP = 40;

  function dsKey() {
    try { return (localStorage.getItem('quant_bricks_ds_key') || '').trim(); } catch (e) { return ''; }
  }

  /* 行情特征，喂给模型做决策依据 */
  function marketCtx() {
    var bars = S.bars, n = bars.length, closes = bars.map(function (b) { return b.close; });
    var sum = 0, i;
    for (i = 0; i < n; i++) sum += closes[i];
    var rets = [];
    for (i = 1; i < n; i++) rets.push(closes[i] / closes[i - 1] - 1);
    var ar = 0;
    for (i = 0; i < rets.length; i++) ar += rets[i];
    ar /= rets.length;
    var vr = 0;
    for (i = 0; i < rets.length; i++) vr += Math.pow(rets[i] - ar, 2);
    return {
      n: n, avg: sum / n, hi: Math.max.apply(null, closes), lo: Math.min.apply(null, closes),
      ar: ar * 100, vol: Math.sqrt(vr / rets.length) * 100, last: closes[n - 1]
    };
  }

  function tplCatalog() {
    return TEMPLATES.map(function (t) {
      var ps = t.prm.map(function (p) { return p.k + ' ' + p.min + '-' + p.max + ' 步' + p.step; }).join('，');
      return '- ' + t.id + ' ' + t.zh + '：' + (ps || '无参数');
    }).join('\n');
  }

  function aiPrompt(n, ctx) {
    return '你是A股量化策略分析师。基于下面的行情，从给定模板库中生成 ' + n + ' 个有差异的日线交易策略。\n' +
      '标的：' + (S.name || S.code) + '（' + S.code + '），回测区间 ' + S.bars[0].date + ' ~ ' +
      S.bars[S.bars.length - 1].date + '，共 ' + ctx.n + ' 根日线。\n' +
      '行情特征：均价 ' + ctx.avg.toFixed(2) + '，区间 [' + ctx.lo.toFixed(2) + ',' + ctx.hi.toFixed(2) +
      ']，日均波动 ' + ctx.vol.toFixed(2) + '%，日均收益 ' + ctx.ar.toFixed(3) + '%，最新收盘 ' + ctx.last.toFixed(2) + '。\n\n' +
      '只能使用以下模板（tpl 必须是这些 id，vals 顺序与范围必须严格遵守）：\n' + tplCatalog() + '\n\n' +
      '要求：\n' +
      '1. 风格尽量分散（趋势/反转/突破/动量/量价/摆动都要覆盖），参数不要扎堆重复；\n' +
      '2. sl 为止损百分比，1~8；tp 为止盈百分比，3~20；\n' +
      '3. name 为 10 字内中文策略名，why 为 40 字内一句话理由（结合上面的行情特征）；\n' +
      '4. 只返回纯 JSON 数组，不要 markdown，不要注释，长度 ' + n + '，每项格式：\n' +
      '{"tpl":"ma","vals":[5,20],"sl":3,"tp":9,"name":"短均线跟随","why":"震荡市里快线先动"}';
  }

  function aiGenerate(n, ctx) {
    var key = dsKey();
    if (!key) {
      if (window.openKeyGate) window.openKeyGate();
      return Promise.reject(new Error('未填写 DeepSeek API Key'));
    }
    var ctl = window.AbortController ? new AbortController() : null;
    var timer = setTimeout(function () { if (ctl) ctl.abort(); }, 60000);
    return fetch('https://api.deepseek.com/v1/chat/completions', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json', Authorization: 'Bearer ' + key },
      body: JSON.stringify({
        model: AI_MODEL,
        messages: [{ role: 'user', content: aiPrompt(n, ctx) }],
        temperature: 0.9,
        max_tokens: 8192
      }),
      signal: ctl ? ctl.signal : undefined
    }).then(function (r) {
      clearTimeout(timer);
      if (!r.ok) {
        return r.text().then(function (t) {
          throw new Error('HTTP ' + r.status + ' ' + String(t).slice(0, 100));
        });
      }
      return r.json();
    }).then(function (d) {
      var txt = (((d.choices || [])[0] || {}).message || {}).content || '';
      var s = txt.replace(/```json/gi, '').replace(/```/g, '');
      var a = s.indexOf('['), b = s.lastIndexOf(']');
      if (a < 0 || b <= a) throw new Error('返回内容不是 JSON 数组');
      var arr = JSON.parse(s.slice(a, b + 1));
      if (!Array.isArray(arr) || !arr.length) throw new Error('返回数组为空');
      return arr;
    });
  }

  /* 把 AI 返回的一项转成可回测策略（越界参数一律夹紧） */
  function aiToStrategy(o, id) {
    if (!o || typeof o !== 'object') return null;
    var tpl = null, i;
    for (i = 0; i < TEMPLATES.length; i++) if (TEMPLATES[i].id === o.tpl) tpl = TEMPLATES[i];
    if (!tpl) return null;
    var vals = [];
    for (i = 0; i < tpl.prm.length; i++) {
      var p = tpl.prm[i];
      var raw = o.vals && o.vals.length ? parseFloat(o.vals[i]) : NaN;
      var v = isFinite(raw) ? raw : pickVal(p);
      v = clamp(v, p.min, p.max);
      v = +(Math.round(v / p.step) * p.step).toFixed(p.step < 1 ? 1 : 0);
      vals.push(v);
    }
    var sl = parseFloat(o.sl), tp = parseFloat(o.tp);
    var m = {
      id: id, tpl: tpl, zh: tpl.zh, grp: tpl.grp, vals: vals, label: tpl.fmt(vals),
      sl: round1(clamp(isFinite(sl) ? sl : 3, 0.5, 20)),
      tp: round1(clamp(isFinite(tp) ? tp : 9, 1, 60)),
      src: 'ai',
      aiName: String(o.name || '').replace(/\s+/g, '').slice(0, 14),
      why: String(o.why || '').replace(/\s+/g, '').slice(0, 48)
    };
    m.sig = tpl.calc(S.bars, vals);
    backtest(m);
    return m;
  }

  function genBatch() {
    if (!S.bars.length) { toast('行情还没载入好'); return; }
    if (S.busy) return;
    var n = clamp(parseInt($('bkCount').value, 10) || 30, 5, 120);
    $('bkCount').value = n;
    $('bkNote').textContent = '共 ' + n + ' 个 · 可自定义 5–120';

    stopPlay();
    S.busy = true;
    S.revealed = 0;
    S.cur = -1;
    $('bkGen').disabled = true;
    $('feedZone').classList.add('scanning');
    $('fzFeedState').textContent = 'AI 生成中…';
    clearAll();

    var seedId = ++S.genToken;
    var aiN = Math.min(n, AI_CAP);
    pushLog('ai', 'AI', '请求 DeepSeek 生成 ' + aiN + ' 个策略 · ' + S.code);

    aiGenerate(aiN, marketCtx()).then(function (raw) {
      if (S.genToken !== seedId) return;
      var items = [], seen = {};
      for (var i = 0; i < raw.length && items.length < n; i++) {
        var m = aiToStrategy(raw[i], items.length + 1);
        if (!m) continue;
        var sig = m.tpl.id + '|' + m.vals.join(',');
        if (seen[sig]) continue;
        seen[sig] = 1;
        items.push(m);
      }
      var used = items.length;
      while (items.length < n) items.push(makeStrategy(items.length + 1));
      pushLog('ok', 'AI', 'DeepSeek 返回 ' + raw.length + ' 条 · 采用 ' + used + ' 条' +
        (used < n ? ' · 本地补足 ' + (n - used) + ' 条' : ''));
      revealAll(items, n, used);
    }).catch(function (err) {
      if (S.genToken !== seedId) return;
      pushLog('warn', 'AI', 'DeepSeek 生成失败：' + err.message + ' · 回退本地模板');
      toast('DeepSeek 生成失败，已回退本地策略');
      var items = [];
      for (var i = 0; i < n; i++) items.push(makeStrategy(i + 1));
      revealAll(items, n, 0);
    });
  }

  /* 逐块揭示 + 回测播报 */
  function revealAll(items, n, aiUsed) {
    var seedId = S.genToken;
    S.list = items;
    $('fzFeedState').textContent = '回测中 0/' + n;

    var counters = { S: 0, A: 0, B: 0 };
    function tick() {
      if (S.genToken !== seedId) return;
      var idx = S.revealed;
      if (idx >= n) { return finish(); }
      var m = S.list[idx];
      // 生成过程中先按评分粗分档，最终统一修正
      m.grade = m.score >= 16 ? 'S' : m.score >= 6 ? 'A' : 'B';
      m.pct = clamp(Math.round(50 + m.score), 4, 100);
      counters[m.grade]++;
      $('fzPool').insertAdjacentHTML('beforeend', brickHtml(m, idx));
      laneEl(m.grade).insertAdjacentHTML('beforeend', cardHtml(m, idx));
      $('fzPoolN').textContent = S.revealed + 1 + ' 块';
      countEl(m.grade).textContent = counters[m.grade];
      $('fzLn' + m.grade).textContent = counters[m.grade] + ' 块';
      S.revealed++;
      $('fzFeedState').textContent = '回测中 ' + S.revealed + '/' + n;
      pushLog(m.totRet >= 0 ? 'up' : 'dn', '回测', '#' + m.id + ' ' + (m.aiName || m.zh) + ' · ' +
        pct(m.totRet) + ' · 胜率 ' + m.win.toFixed(0) + '% · ' + m.trades.length + ' 笔');
      if (S.revealed % 3 === 0 || S.revealed === n) {
        toast('#' + m.id + ' ' + (m.aiName || m.zh) + ' · ' + pct(m.totRet));
      }
      if (S.revealed >= n) { finish(); return; }
      S.genTimer = setTimeout(tick, Math.max(24, 130 / S.genSpeed));
    }

    function finish() {
      if (S.genToken !== seedId) return;
      gradeAll();
      renderPool();
      renderLanes();
      S.busy = false;
      $('bkGen').disabled = false;
      $('feedZone').classList.remove('scanning');
      $('fzFeedState').textContent = (aiUsed > 0 ? 'DeepSeek + 本地回测' : '本地批量回测') + ' · ' + n + ' 块';
      var best = S.list.slice().sort(function (a, b) { return b.score - a.score; })[0];
      var bestIdx = S.list.indexOf(best);
      pushLog('warn', '批次', '完成 ' + n + ' 块' + (aiUsed > 0 ? '（AI ' + aiUsed + ' 条）' : '') +
        ' · 最佳 #' + best.id + ' ' + (best.aiName || best.zh) + ' ' + pct(best.totRet));
      select(bestIdx);
      toast('本批最佳：#' + best.id + ' ' + (best.aiName || best.zh) + ' ' + pct(best.totRet) + '，评级 ' + best.grade);
    }

    setTimeout(tick, 60);
  }

  /* ---------- 行情刷新 ---------- */
  function loadBars(then) {
    var code = ($('bkCode').value || '').replace(/\D/g, '').slice(0, 6);
    if (code.length !== 6) {
      $('bkCode').classList.add('warn');
      toast('请输入 6 位股票代码');
      return;
    }
    $('bkCode').classList.remove('warn');
    $('bkCode').value = code;
    S.code = code;
    $('stamp').textContent = '拉取 ' + code + ' 日线…';
    $('liveDot').className = 'dot off';
    $('liveText').textContent = 'LOADING';
    fetchDaily(code).then(function (res) {
      S.bars = res.bars;
      S.name = res.name;
      $('stamp').textContent = code + ' ' + res.name + ' · 日线 ' + res.bars.length + ' 根';
      $('liveDot').className = 'dot' + (res.sim ? ' off' : '');
      $('liveText').textContent = res.sim ? 'SIM 模拟' : 'LIVE';
      $('thAiTag').textContent = res.sim ? '模拟数据回测' : '本地回测';
      if (res.sim) toast('行情接口不可用，已使用模拟数据');
      pushLog(res.sim ? 'warn' : 'ok', 'DATA', code + ' ' + res.name + ' 日线 ' + res.bars.length + ' 根' +
        (res.sim ? '（模拟）' : ''));
      loadMinute(code);
      if (then) then();
    });
  }

  /* ---------- 事件绑定 ---------- */
  function bind() {
    $('ppTpl').innerHTML = TEMPLATES.map(function (t) {
      return '<option value="' + t.id + '">' + esc(t.zh) + ' · ' + esc(t.grp) + '</option>';
    }).join('');
    ppFill('ma');

    $('ppToggle').addEventListener('click', function () {
      var open = $('ppPanel').hidden;
      $('ppPanel').hidden = !open;
      this.classList.toggle('on', open);
    });
    $('ppTpl').addEventListener('change', function () { ppFill(this.value); });
    $('ppSl').addEventListener('input', ppRr);
    $('ppTp').addEventListener('input', ppRr);
    $('ppRandom').addEventListener('click', function () {
      ppFill(PP.tpl.id, null, PP.sl, PP.tp);
      toast('已重新随机 ' + PP.tpl.zh + ' 参数');
    });
    $('ppApply').addEventListener('click', applyParams);
    $('ppPanel').addEventListener('click', function (e) {
      var b = e.target.closest('[data-pre]');
      if (!b) return;
      var p = PRESETS[b.getAttribute('data-pre')];
      if (!p) return;
      $('ppSl').value = p[0];
      $('ppTp').value = p[1];
      ppRr();
      toast('已套用预设：止损 ' + p[0] + '% / 止盈 ' + p[1] + '%');
    });
    $('dtTune').addEventListener('click', function () { if (S.cur >= 0) openTune(S.cur); });

    $('bkGen').addEventListener('click', function () {
      var code = ($('bkCode').value || '').replace(/\D/g, '');
      if (code.length === 6 && code !== S.code) {
        loadBars(genBatch);
      } else {
        genBatch();
      }
    });
    $('feedAgain').addEventListener('click', genBatch);
    $('feedClear').addEventListener('click', function () {
      if (S.busy) return;
      clearAll();
      $('fzFeedState').textContent = '已清空';
      toast('积木已清空');
    });
    $('btnRefresh').addEventListener('click', function () {
      if (S.busy) return;
      loadBars(genBatch);
    });
    $('bkCount').addEventListener('change', function () {
      var n = clamp(parseInt(this.value, 10) || 30, 5, 120);
      this.value = n;
      $('bkNote').textContent = '共 ' + n + ' 个 · 可自定义 5–120';
    });
    $('bkCode').addEventListener('input', function () { this.value = this.value.replace(/\D/g, ''); });
    $('bkCode').addEventListener('keydown', function (e) { if (e.key === 'Enter') $('bkGen').click(); });

    var pool = $('fzPool');
    pool.addEventListener('mouseover', function (e) {
      var b = e.target.closest('.fz-blk');
      if (b) showTip(+b.getAttribute('data-i'), e);
    });
    pool.addEventListener('mousemove', function (e) {
      if (e.target.closest('.fz-blk')) placeTip(e);
    });
    pool.addEventListener('mouseout', function (e) {
      if (e.target.closest('.fz-blk')) hideTip();
    });
    pool.addEventListener('click', function (e) {
      var b = e.target.closest('.fz-blk');
      if (b) {
        var i = +b.getAttribute('data-i');
        select(i);
        openDetail(i);
        hideTip();
      }
    });

    var body = $('fzBody');
    body.addEventListener('mouseover', function (e) {
      var c = e.target.closest('.fz-card');
      if (c) showTip(+c.getAttribute('data-i'), e);
    });
    body.addEventListener('mousemove', function (e) {
      if (e.target.closest('.fz-card')) placeTip(e);
    });
    body.addEventListener('mouseout', function (e) {
      if (e.target.closest('.fz-card')) hideTip();
    });
    body.addEventListener('click', function (e) {
      var c = e.target.closest('.fz-card');
      if (c) {
        var i = +c.getAttribute('data-i');
        select(i);
        openDetail(i);
        hideTip();
      }
    });

    $('dtClose').addEventListener('click', closeDetail);
    $('detailMask').addEventListener('click', function (e) {
      if (e.target === $('detailMask')) closeDetail();
    });
    document.addEventListener('keydown', function (e) {
      if (e.key === 'Escape' && !$('detailMask').hidden) closeDetail();
    });

    $('oppRanks').addEventListener('click', function (e) {
      var r = e.target.closest('.rk');
      if (r) select(+r.getAttribute('data-i'));
    });

    $('thPlay').addEventListener('click', function () {
      if (S.playing) stopPlay(); else startPlay();
    });
    $('thReplay').addEventListener('click', function () {
      if (S.cur < 0) { toast('先点一块积木'); return; }
      drawChart(S.list[S.cur]);
      startPlay();
    });
    $('thSpeed').addEventListener('click', function (e) {
      var b = e.target.closest('.seg');
      if (!b) return;
      S.speed = +b.getAttribute('data-sp');
      var segs = this.querySelectorAll('.seg');
      for (var i = 0; i < segs.length; i++) segs[i].classList.toggle('on', segs[i] === b);
    });
    $('fzSpeed').addEventListener('click', function (e) {
      var b = e.target.closest('.seg');
      if (!b) return;
      S.genSpeed = +b.getAttribute('data-sp');
      var segs = this.querySelectorAll('.seg');
      for (var i = 0; i < segs.length; i++) segs[i].classList.toggle('on', segs[i] === b);
    });

    document.addEventListener('click', function (e) {
      if (!e.target.closest('#fzPool') && !e.target.closest('#fzBody')) hideTip();
    });
  }

  /* ---------- 启动 ---------- */
  function boot() {
    var txts = ['初始化积木引擎…', '装载策略模板…', '连接行情通道…', '准备积木矩阵…'];
    var i = 0;
    var timer = setInterval(function () {
      i++;
      $('bootBar').style.width = (i * 25) + '%';
      if (txts[i]) $('bootTxt').textContent = txts[i];
      if (i >= 4) {
        clearInterval(timer);
        setTimeout(function () {
          $('boot').classList.add('done');
          setTimeout(function () { $('boot').style.display = 'none'; }, 600);
          pushLog('ok', '引擎', '积木引擎就绪 · ' + TEMPLATES.length + ' 类策略模板已装载');
          startOppTicker();
          startAmbientLog();
          loadBars(function () { genBatch(); });
        }, 180);
      }
    }, 240);
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', function () { bind(); boot(); });
  } else {
    bind(); boot();
  }
})();
