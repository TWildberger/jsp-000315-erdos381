module

public import Erdos381.Basic
public import Erdos381.AnalyticTools
public import Erdos381.Log2Log3Measure
public import Erdos381.LowerBound
public import Erdos381.UpperBound
public import Erdos381.HoheiselZFR
public import Erdos381.HoheiselZeroDensity
public import Erdos381.Hoheisel

/-!
# Erdős Problem #381 (`JSP-000315`) — Two-Sided Growth of Highly Composite Numbers

Authors: Tyler Wildberger (ORCID: 0009-0004-8896-0539) and Anugya Sood (Department of Philosophy,
The Hebrew University of Jerusalem, ORCID: 0009-0007-0497-5998)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Complete, unconditional, `0`-`sorry`, `0`-custom-axiom, `0`-`native_decide` Lean 4.36.0
formalization of both Erdős's 1944 prime-swap lower bound (`Q(x) ≥ (log x)^(1 + c)`) and
Nicolas's 1971 superior-highly-composite upper bound (`Q(x) ≤ (log x)^C`), including first-principles
formalizations of Padé irrationality measure of `log₂(3/2)`, Littlewood's zero-free region,
Carlson's `L²` zero-density theorem, and Hoheisel's short-interval prime theorem.
-/
