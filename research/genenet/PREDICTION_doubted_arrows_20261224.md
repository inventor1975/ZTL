# Prediction, written BEFORE the judge is run on doubted arrows (2026-12-24, Logik2)

Network: the yeast cell-cycle network of Li et al. 2004 as entered in `yeast_li2004.json` (29 arrows and 5 self-degradation
loops = 34 elements). Step 1 (`yeast_cycle.py`) is done: the judge reproduces Tables 1 and 2.

Question of step 2. One element at a time is marked DIRTY: it is not known whether the arrow (or the loop) is there. The judge
is asked, for each of the 7 fixed points, "is this state still a fixed point?", and for each of the 12 steps of the pathway,
"is the next state still the one in Table 2?". EARNED means: yes, whatever the reading of the dirty element.

Prediction A (fixed points; reasoned by hand, I am fairly sure). Of the 34 x 7 = 238 questions, 235 are EARNED and 3 are not:
- the fixed point with basin 151 (SBF and Cln1,2 on) is lost when SBF -> Cln1,2 is in doubt;
- the fixed points with basins 109 and 7 that have MBF and Sic1 on are lost when Sic1 -| Clb5,6 is in doubt.
In particular the G1 fixed point (basin 1764) stays a fixed point under doubt of every one of the 34 elements.

Prediction B (pathway; a rough guess, not reasoned step by step). Between 18 and 26 of the 34 elements break at least one of
the 12 steps when in doubt. The G1 state survives every single doubt, the road to it does not.

What would count against me: any number outside these.
