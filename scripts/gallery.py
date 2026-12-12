"""Produce the offline comparison page. All data are from actual tilings."""
from pathlib import Path
import json
from figure_style import (
    ACCENT, CANVAS, CELL_BG, CORAL, DARK, FONT, GOLD, LINE, MUTED, NUMERALS, TEAL, TEXT,
)
from stable import models
from verify import one, tiles, features, check

OUT = Path(__file__).resolve().parents[1] / "examples" / "Gallery.html"

def panels():
    if not __debug__:
        raise RuntimeError("Run without -O so that all tiling checks are active.")
    rooms=[]
    ref=None
    for n in [5,6,7]:
        w=n+1
        fixed={}
        for model in models(2,1,n):
            X,Y,h,e,f=model
            a,b=(X-Y)//2,w-(X+Y)//2
            key=(a if n%2==0 else 1-a,b,h,e)
            for i,board in enumerate(sorted(one(n,w,model))):
                fixed[key+(i,)]=board
        if ref is None: ref=sorted(fixed)
        assert ref==sorted(fixed) and len(ref)==50
        direct=set(tiles(n,w,2))
        assert set(fixed.values())=={a for a in direct if len(features(a,w))==1}
        extra=sorted(direct-set(fixed.values()))
        assert len(extra)=={5:10,6:8,7:0}[n]
        def encode(a):
            check(a,n,w,2)
            return [a,features(a,w)]
        rooms.append([[encode(fixed[i]) for i in ref],[encode(a) for a in extra]])
    return json.dumps(rooms,separators=(',',':'))


# Keep the diagrams and this self-contained page on the same palette.
THEME = f"""\
  --canvas:{CANVAS}; --panel:{CELL_BG}; --ink:{TEXT}; --muted:{MUTED};
  --line:{LINE}; --dark:{DARK}; --accent:{ACCENT};
  --horizontal:{TEAL}; --vertical:{GOLD}; --monomer:{CORAL};
  font-family:{FONT};
  {NUMERALS};"""

TEMPLATE = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Rectangular tatami tilings with two monomers</title>
<style>
:root {
__THEME__
  color-scheme:dark;
  font-feature-settings:"lnum" 1, "tnum" 1;
  color:var(--ink);
  background:var(--canvas);
}
* { box-sizing:border-box }
body, h1, h2, h3, p, figure { margin:0 }
body { font-size:16px; line-height:1.55 }
main { max-width:1120px; margin:auto; padding:clamp(22px,4vw,50px) 4% 48px }
header { display:grid; grid-template-columns:1.8fr 1fr; gap:28px; align-items:center }
.kicker { color:var(--accent); font-size:12px; letter-spacing:.14em; text-transform:uppercase; font-weight:bold }
h1, h2, h3 { line-height:1.2 }
h1 { font-size:clamp(30px,4vw,44px); letter-spacing:-.025em; margin:8px 0 14px; text-wrap:balance }
h2 { font-size:clamp(21px,3vw,24px) }
h3 { font-size:18px }
p { color:var(--muted); max-width:58ch }
table { width:100%; border-collapse:collapse; text-align:right; white-space:nowrap }
th, td { padding:5px 7px; border-bottom:1px solid var(--line) }
thead { color:var(--muted); font-size:14px }
th:first-child { text-align:left; padding-left:0 }
tr > :last-child { padding-right:0 }
tbody td:last-child { color:var(--accent); font-weight:bold }
.legend, .key, .options, .heading, .pager, label, .key span {
  display:flex; align-items:center; flex-wrap:wrap;
}
.legend, .heading { justify-content:space-between; gap:8px }
.legend { margin:24px 0 12px; font-size:15px }
.key, .options { gap:10px 22px }
.key span, label { gap:8px }
.key i { border-radius:2px }
.horizontal { width:28px; height:14px; background:var(--horizontal) }
.vertical { width:14px; height:28px; background:var(--vertical) }
.monomer { width:16px; height:16px; background:var(--monomer) }
label { cursor:pointer; min-height:44px }
input { margin:0; width:18px; height:18px; accent-color:var(--accent); cursor:pointer }
section { border-top:1px solid var(--line); padding-top:18px }
section + section { margin-top:26px }
.heading { margin-bottom:14px }
.pager { justify-content:center; flex-wrap:nowrap; gap:6px }
button, output { font:inherit; font-variant-numeric:inherit; font-feature-settings:inherit }
button {
  color:var(--ink); background:var(--panel); border:1px solid var(--line); border-radius:6px;
  width:44px; height:44px; cursor:pointer; font-size:21px; line-height:1;
}
button:hover { color:var(--accent); border-color:var(--accent) }
:focus-visible { outline:2px solid var(--accent); outline-offset:3px }
output { min-width:7ch; text-align:center }
.row { display:grid; grid-template-columns:repeat(3,minmax(0,1fr)); gap:18px }
figure, aside { background:var(--panel); border-radius:8px; padding:16px 8% 20px }
figcaption { text-align:center; font-weight:bold; font-size:17px; margin-bottom:12px }
figcaption span { font-size:14px; font-weight:normal; color:var(--muted) }
figcaption span::before { content:"· " }
svg { display:block; width:100%; aspect-ratio:8/7 }
.layer { fill:none; stroke:var(--dark); stroke-dasharray:.14 .1; stroke-width:.055 }
.center { fill:var(--dark); stroke:var(--ink); stroke-width:.0625 }
.caption { margin-top:12px; font-size:15px; max-width:90ch }
.extra .pager { margin-top:12px }
aside { align-self:start; background:transparent; padding:22px 6% }
aside p { margin-top:10px; font-size:15px }
@media (max-width:840px) {
  header { grid-template-columns:1fr; gap:14px }
  table { max-width:440px }
  .row { gap:12px }
  figure { padding:12px 5% }
  aside { padding:10px 2% }
}
@media (max-width:640px) {
  .row { grid-template-columns:repeat(2,minmax(0,1fr)) }
  .row > :last-child { grid-column:1/-1 }
  #single > :last-child { width:calc((100% - 12px)/2); justify-self:center }
  figcaption span { display:block }
  figcaption span::before { content:none }
  .key, .options { gap:6px 14px }
  .pager { gap:2px }
  .legend, .caption, .pager { font-size:14px }
  aside { padding:10px 0 }
}
@media (max-width:365px) {
  .extra { grid-template-columns:1fr }
  .extra figure { max-width:240px; margin:auto }
  th, td { padding:5px 3px }
  table { font-size:14px }
}
</style>
</head>
<body>
<main>
<header>
  <div>
    <div class="kicker">Rectangular tatami tilings</div>
    <h1>Fifty tilings from height seven onward</h1>
    <p>Each rectangle is one column wider than it is tall. We count tilings by dominoes and exactly two monomers in which no four tiles meet at a point.</p>
  </div>
  <table aria-label="Number of tilings by size and number of turns">
    <thead><tr><th scope="col">Size</th><th scope="col">One turn</th><th scope="col">Two turns</th><th scope="col">Total</th></tr></thead>
    <tbody id="totals"></tbody>
  </table>
</header>
<noscript>This offline gallery requires JavaScript to display the tilings.</noscript>
<div class="legend">
  <div class="key">
    <span><i class="horizontal"></i>Horizontal domino</span>
    <span><i class="vertical"></i>Vertical domino</span>
    <span><i class="monomer"></i>Monomer</span>
  </div>
  <div class="options">
    <label><input type="checkbox" id="mark" checked>Turn centers</label>
    <label><input type="checkbox" id="layer">Turn layers</label>
  </div>
</div>
<section>
  <div class="heading">
    <h2>One turn</h2>
    <div class="pager">
      <button id="prev" aria-label="Previous triple" aria-controls="single">←</button>
      <output id="pos" aria-label="Triple" aria-live="polite"></output>
      <button id="next" aria-label="Next triple" aria-controls="single">→</button>
    </div>
  </div>
  <div id="single" class="row"></div>
  <p class="caption">The arrows advance all three boards together. Each triple has corresponding corner parameters. Within each group we order the tilings by their encodings.</p>
  <p class="caption">A dot marks the center of a 2 × 2 block of parallel dominoes or the center of an interior monomer. The dashed diagonal through the dot is the turn layer.</p>
</section>
<section>
  <div class="heading"><h2>Two turns</h2></div>
  <div class="row extra">
    <div id="extra0">
      <div id="view0"></div>
      <div class="pager">
        <button id="back0" aria-label="Previous 5 by 6 tiling" aria-controls="view0">←</button>
        <output id="num0" aria-label="5 by 6 tiling" aria-live="polite"></output>
        <button id="more0" aria-label="Next 5 by 6 tiling" aria-controls="view0">→</button>
      </div>
    </div>
    <div id="extra1">
      <div id="view1"></div>
      <div class="pager">
        <button id="back1" aria-label="Previous 6 by 7 tiling" aria-controls="view1">←</button>
        <output id="num1" aria-label="6 by 7 tiling" aria-live="polite"></output>
        <button id="more1" aria-label="Next 6 by 7 tiling" aria-controls="view1">→</button>
      </div>
    </div>
    <aside>
      <h3>7 × 8 · No two-turn tilings</h3>
      <p>Two turn centers would have to lie at least six units apart horizontally. The boundary conditions would then force at least three monomers, one more than the two available.</p>
    </aside>
  </div>
  <p class="caption">The two sets can be browsed independently.</p>
</section>
</main>
<script>
const boards=DATA;
const $ = id => document.getElementById(id);
const pos = [0, 0, 0];
const counts = [boards[0][0].length, boards[0][1].length, boards[1][1].length];
const shade = {'>':'var(--horizontal)', 'v':'var(--vertical)', 'o':'var(--monomer)'};
const turnName = {H:'horizontal pair', V:'vertical pair', O:'interior monomer'};

$('totals').innerHTML = boards.map(([single, extra], i) =>
  '<tr><th scope="row">' + (i+5) + ' × ' + (i+6) + '</th><td>' + single.length +
  '</td><td>' + extra.length + '</td><td>' + (single.length+extra.length) + '</td></tr>'
).join('');

function board(i, type, k) {
  const n = i+5, w = n+1, [a, marks] = boards[i][type][k];
  const size = n + ' × ' + w, total = boards[i][type].length;
  let body = '';
  for (let t=0; t<a.length; t++) {
    const c = a[t], x = t%w, y = Math.floor(t/w);
    if (!shade[c]) continue;
    const width = c==='>' ? 2 : 1, height = c==='v' ? 2 : 1;
    body += '<rect x="' + (x+.03125) + '" y="' + (y+.03125) +
            '" width="' + (width-.0625) + '" height="' + (height-.0625) +
            '" rx=".0625" fill="' + shade[c] + '"/>';
  }
  // Each diagonal has equation x + y = p in coordinates from the lower left.
  if ($('layer').checked) {
    for (const [,x,y] of marks) {
      const p = x+y, left = Math.max(0,p-n), right = Math.min(w,p);
      body += '<path class="layer" d="M' + left + ' ' + (p-left) +
              ' L' + right + ' ' + (p-right) + '"/>';
    }
  }
  if ($('mark').checked) {
    for (const [,x,y] of marks) {
      body += '<circle class="center" cx="' + x + '" cy="' + y + '" r=".1875"/>';
    }
  }
  const turns = marks.map(([kind,x,y]) => turnName[kind] + ' at (' + x + ', ' + y + ')').join(' and ');
  const description = size + ' tiling ' + (k+1) + ' of ' + total + ' with ' + turns +
                      ', measured from the lower left corner.';
  return '<figure><figcaption>' + size + ' <span>' + total + ' tilings</span></figcaption>' +
         '<svg role="img" aria-label="' + description + '" viewBox="0 0 ' + w + ' ' + n + '">' +
         '<g transform="translate(0 ' + n + ') scale(1 -1)">' + body + '</g></svg></figure>';
}

function draw() {
  $('single').innerHTML = boards.map((_,i) => board(i,0,pos[0])).join('');
  $('pos').textContent = (pos[0]+1) + ' / ' + counts[0];
  for (let j=0; j<2; j++) {
    $('view'+j).innerHTML = board(j,1,pos[j+1]);
    $('num'+j).textContent = (pos[j+1]+1) + ' / ' + counts[j+1];
  }
}

function step(i, by) {
  pos[i] = (pos[i] + by + counts[i]) % counts[i];
  draw();
}
$('prev').onclick = () => step(0,-1);
$('next').onclick = () => step(0,1);
for (let j=0; j<2; j++) {
  $('back'+j).onclick = () => step(j+1,-1);
  $('more'+j).onclick = () => step(j+1,1);
}
$('mark').onchange = $('layer').onchange = draw;
draw();
</script>
</body>
</html>
"""

if __name__ == "__main__":
    OUT.parent.mkdir(parents=True, exist_ok=True)
    page = TEMPLATE.replace("__THEME__", THEME).replace("=DATA;", "=" + panels() + ";")
    OUT.write_text(page, encoding="utf-8", newline="\n")
