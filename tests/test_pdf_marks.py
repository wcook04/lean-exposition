"""Exercise the PDF placement of a single-digit equation label."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import pdf_marks


class PdfMarks(unittest.TestCase):
    def test_numbered_display_with_an_adjacent_prose_reference(self):
        markdown = r"Apply (1) for this estimate $$x + y = z. \tag{1}$$ The bound follows."
        start = markdown.index("for this")
        end = markdown.index(" The bound")

        def word(text, x, y):
            return {
                "page": 1, "box": [x, y, x + 12, y + 8],
                "text": text, "n": pdf_marks.norm(text),
            }

        words = [
            word("Apply", 60, 40), word("(1)", 86, 40), word("for", 101, 40),
            word("this", 118, 40), word("estimate", 138, 40),
            word("x", 150, 55), word("+", 165, 55), word("y", 180, 55),
            word("(1)", 270, 55), word("The", 60, 70), word("bound", 80, 70),
            word("follows.", 112, 70),
        ]
        with TemporaryDirectory() as temp:
            root = Path(temp)
            paper, ties, output = (root / name for name in ("paper.md", "ties.json", "marks.json"))
            paper.write_text(markdown)
            ties.write_text(json.dumps({"ties": [{"phrase": "estimate", "at": f"b{start}-{end}"}]}))
            argv = ["pdf_marks.py", str(root / "paper.pdf"), str(paper), str(ties), str(output)]
            with patch.object(sys, "argv", argv), patch.object(pdf_marks, "pdf_words", return_value=([(300, 200)], words)):
                pdf_marks.main()
            marks = json.loads(output.read_text())

        self.assertEqual(marks["unplaced"], [])
        self.assertEqual(marks["marks"]["estimate"]["boxes"], [[1, 150, 55, 282, 63]])
