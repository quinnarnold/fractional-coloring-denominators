Large denominators and optimal multiplicities in fractional graph coloring
==========================================================================

Lean v4.36.0, Mathlib tag v4.36.0
Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842
Project source commit (private repository) 91c062a1ecc126f50ee7a0dbca73e65f634b0e14

The commit identifies the local source snapshot from which this package
was made. The complete project sources for these proofs are included.
You do not need access to a separate repository. The SHA-256 digest of
Theory/ColorPaper.lean, which states both theorems, is
bd85f126fca985a315dc61459aefd971c526ba22c97b35934f35d78de6104de3.

Building the supplement
-----------------------

With Git and elan installed, run the following in the directory containing
lean-toolchain and lakefile.toml (anc/ in the article source archive).

    lake exe cache get
    lake build Theory.ColorPaper
    lake env lean Check.lean

The first command obtains the precompiled dependency cache. It can be
omitted when building dependencies from source. The manifest pins Mathlib
and its dependencies. No separately installed copy of this project is
needed. Check.lean should report only the standard axioms propext,
Classical.choice and Quot.sound, or subsets of these.

Reading the formal statements
-----------------------------

Theorem 1. Theory.ColorPaper.theorem1 gives the bounds for both maxima
by applying ColorExtrema.corollary. Below we omit the prefix Theory.
ColorExtrema.possible ranges over simple graphs on Fin n, and maximum
takes the natural supremum. One branch asks for the denominator of an
attained reduced optimum. The other asks for the least multiplicity among
optimal colorings of graphs with value three. The theorem gives attainment
and two-sided bounds for all sufficiently large n. The function bits uses
the natural logarithm divided by log 2. The derived limit of the quotient
by n log_2 n is ColorExtrema.leading.

The covering formulation uses ColorLP.Stable for the finite independent
sets and ColorLP.Cover for nonnegative real weights of load at least one.
Minimum includes attainment and minimality at a/b with b positive. In
GraphEdge, Colouring assigns t-subsets of a palette of size k, disjoint
across edges. Optimal compares attained ratios by cross multiplication.
ColorLP.attainment, minimum_iff_optimal and least_multiplicity give the
equivalence and determinant bound. The bound is squared to avoid roots.

Theorem 2. ColorPaper.theorem2 gives the finite graph pair for every
epsilon > 0 and every sufficiently large n. The declaration uses a
SimpleGraph, connectivity by paths, a nonedge uv, ordinary chromatic
number four before and after AddEdge, the lower bound on q and a common
vertex cover of size at most n^epsilon. The old Minimum equals 3, and
for positive t a (3t:t)-coloring exists exactly when q divides t.
Every such coloring has intersection size at u,v equal to t/q.

The new Minimum is a/b with a,b coprime. The same witnesses give
3 < a/b <= 3 + 4/(9q) and p n = q(a/b - 3) tending to 1/3. The proof
unpacks ColorLimit.theorem_one and uses p n < 4/9 eventually. The paper
obtains 4/(9q) directly from the recoloring for R >= 2. The weaker
1/(2q - 1) in ColorValue.Inserted is the general repair bound used
inside the construction, not the final estimate.

Construction and estimates
--------------------------

In ColorFamilies, a Key specifies a product of mask families, a rank
and a mixed prefix. The parameters p, s and L in this part of the code
are the number of inspected bit pairs, the tail length and the number
of markers, respectively. The paper denotes them by omega, h_0 and
kappa. The raw_group construction gives the traversal and the disjoint
products of directed steps in the ordering lemma. Its counting estimates are
cubic_discards, key_poly and eventual_parameters. Plan orders the groups
and specifies the rows. Plan.prefix_bounds and joined_grids give the
growth in the multiplier lemma in powers of two, including the nonzero integer
endpoint for a list of grids.

ColorControls.Indexed.Wiring.residuals bounds the sum of the absolute
row errors for a weighted palette. Here D bounds the number of controls
called n_c in the paper. In ColorControls.Controls.Counter, wire j and
acc j carry the paper's Bit_j and Avg_j. The set bits j is the intended
bit set on the extended indices, denoted by Bit_j with a hat in Appendix A.
The recurrence H r p gives Gamma_p, but readingLoss r uses
(2^r - 1) Gamma_r + 2^(r+1) in place of Psi_r. Thus rowFactor r is
E_r + 3 (Gamma_r + 2^r). The paper proves its smaller constant directly.
ColorPrice.assemble gives both estimates on the edge cost for a grid
list within the vertex budget.
ColorScale.denominators gives finite bounds for both denominators and
a cover of size at most w with w^j <= n for integers j >= 1 and r >= 2j.

The formal graph and the paper graph
------------------------------------

The formalization proves the same two statements with a different
graph. ColorGraph uses one name per distinct signal value in the exhibited
coloring of multiplicity q, including the sets in one halving chain.
Each name has a triangle X, W, R and a mirror Y, where R is X' in the
paper. The separate reference triangle remains in place. A split of the
full set into itself and the empty set, with its split vertex adjacent
to B, forces the value of the full name. The graph includes all valid
inclusions, disjointness conditions and size comparisons between names.
Identical tests can share a vertex, so each occurrence still supplies
its inequality while the counting circuit includes all repetitions.

For Theorem 1, ColorScale.denominators uses ColorBuild.pair, which calls
ColorGraph.build_at with the terminal name. For the limit in Theorem 2,
ColorPrice.assemble uses ColorChain.build_at, which joins B to X for
the empty name and adds a second chain of fresh vertices starting at
the initial remainder Pi_0. The endpoint of the inserted edge lies on
this second chain, so the additional comparisons between names do not
restrict the recoloring. The paper gives the construction with distinct
vertices for new signals and a single chain.

The statements of Theorems 1 and 2, including the limit, are formal.
The historical comparisons, the lower bound on cover size
and the explicit rate at the end of Appendix A are paper arguments.

Checked declarations
--------------------

The short names in the paper are unambiguous suffixes of the names
below. Check.lean requests these 18 reports in order.

Theory.ColorPaper.theorem1
Theory.ColorPaper.theorem2
Theory.ColorLP.attainment
Theory.ColorLP.minimum_iff_optimal
Theory.ColorLP.least_multiplicity
Theory.ColorRepair.repair
Theory.ColorFamilies.raw_group
Theory.ColorFamilies.cubic_discards
Theory.ColorFamilies.key_poly
Theory.ColorFamilies.eventual_parameters
Theory.ColorFamilies.Plan.prefix_bounds
Theory.ColorFamilies.joined_grids
Theory.ColorControls.Indexed.Wiring.residuals
Theory.ColorPrice.assemble
Theory.ColorScale.denominators
Theory.ColorLimit.theorem_one
Theory.ColorExtrema.corollary
Theory.ColorExtrema.leading
