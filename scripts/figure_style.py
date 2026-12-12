"""Shared colors and typography for the diagrams and the offline gallery."""

CANVAS = "#111b25"
CELL_BG = "#1d2c38"
TEXT = "#edf3f7"
MUTED = "#b1c3cf"
LINE = "#435765"
DARK = "#101b24"

# Solid tiles and symbols printed on them use opposite text contrasts.
TEAL = "#82bda9"
GOLD = "#dfbe82"
CORAL = "#f69270"
ACCENT = "#8ad8be"
COLORS = {">": TEAL, "<": TEAL, "v": GOLD, "^": GOLD, "o": CORAL}

# Arial has lining numerals even in SVG viewers without OpenType support.
FONT = "Arial, Helvetica, Liberation Sans, sans-serif"
NUMERALS = "font-variant-numeric:lining-nums tabular-nums"


def svg_start(title, description, height, width=1080):
    yield (f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
           f'viewBox="0 0 {width} {height}" role="img" '
           f'font-family="{FONT}" style="{NUMERALS}">')
    yield f"<title>{title}</title>"
    yield f"<desc>{description}</desc>"
    yield f'<rect width="{width}" height="{height}" rx="8" fill="{CANVAS}"/>'
