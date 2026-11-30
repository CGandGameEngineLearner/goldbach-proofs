import New.LiteratureInputs.AveragedColmez
import New.LiteratureInputs.DyadicUnitStatement
import New.LiteratureInputs.DasguptaKakdeLiteral

/-!
# External literature assumptions

This is the sole file in this repository permitted to declare mathematical axioms.
The public conclusions import these declarations through proved adapters; they do
not take the literature assumptions as theorem arguments. An axiom audit must
report these named assumptions in the dependencies of every public conclusion.

Each declaration must have a source statement and a checked dictionary to the
objects below. Derived project input predicates are not substitutes for literal
literature statements.

In particular, this file does not axiomatize either
`LayerUnitSpecialization` or `OddRayClassSpecializations`.
-/

namespace External

/-- **Exact source:** Xinyi Yuan and Shou-Wu Zhang, *On the averaged Colmez
conjecture*, Annals of Mathematics (2) **187**, no. 2 (2018), 533–638,
**Theorem 1.1**. Published version:
https://annals.math.princeton.edu/2018/187-2/p04
DOI: https://doi.org/10.4007/annals.2018.187.2.4

**Correction consulted:** the same authors, *Erratum to “On the averaged Colmez
conjecture”*, Annals of Mathematics (2) **198**, no. 2 (2023), 867–878,
https://doi.org/10.4007/annals.2023.198.2.8 . The erratum repairs Theorem 2.7
used in the proof; the averaged formula assumed here is Theorem 1.1.

**Lean specialization:** the actual CM abelian varieties in `BottomCMModelFamily`,
averaged over all CM types of the constructed CM field. The Faltings metric and
uncompleted finite L-function conventions are matched in
`docs/averaged-colmez.md`. Galois invariance is proved in the adapter,
not included as an extra external assumption. This declaration assumes the
published theorem; it does not formalize its proof. -/
axiom averagedColmez (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : ERHLiteratureInputs.AveragedColmez k

/-- **Exact source:** Samit Dasgupta, Mahesh Kakde, Jesse Silliman and Jiuya Wang,
*The Brumer–Stark Conjecture over Z*, **arXiv:2310.16399v1**, submitted
25 October 2023 (PDF dated 26 October 2023), **Theorem 1.1, printed page 4**,
including equation **(3)** and the hypotheses immediately preceding the theorem
on printed pages 3–4:
https://arxiv.org/abs/2310.16399v1
https://arxiv.org/pdf/2310.16399v1

**Lean specialization:** `F = maximalRealSubfield E`, `H = E(μ_(2^b))`,
`S = S∞ ∪ {v : v ∣ 2}`, and `T = {q}`. The formula retains the inverse
translate of the chosen prime, every finite-order character, the complex
absolute-value condition, and the congruence at `T`. `HasUnitSubStar E` ensures
the required absence of ramification outside 2; the large residue characteristic
condition on `q` supplies the paper's smoothing hypothesis. Complete splitting
is expressed by triviality of the prime stabilizer. These conditions remain
explicit in `DKSWDyadicUnits`. The adapter, rather than this axiom, must verify
them for each ERH application. -/
axiom dkswDyadicUnits (E : Type) [Field E] [NumberField E]
    [NumberField.IsCMField E] [Algebra E New.Ω] (b : ℕ) :
    ERHLiteratureInputs.DKSWDyadicUnits E b

/-- **Exact source:** Samit Dasgupta and Mahesh Kakde, *On the Brumer–Stark
conjecture*, Annals of Mathematics (2) **197**, no. 1 (2023), 289–388,
**Theorem 1.3 (Strong Brumer–Stark), equation (6)**:
https://annals.math.princeton.edu/2023/197-1/p05
DOI: https://doi.org/10.4007/annals.2023.197.1.5

**Text checked:** the authors' PDF dated **15 February 2022**, Theorem 1.3
and equation (6) on printed page **6**, with the definitions and hypotheses
on printed pages 3–6:
https://sites.math.duke.edu/~dasgupta/papers/Brumer-Stark.pdf

**Lean specialization:** the actual abelian CM layer `H = E(μ_(ℓ^b))` over
`F = maximalRealSubfield E`, with `S = S∞ ∪ {v : v ∣ ℓ}` and `T = {D.q}`.
The coefficient ring is the full `ℤ[1/2][Gal(H/F)]` modulo `1+c`.
The module is the full contragredient `ℚ/ℤ`-dual of the divisor ray class
group, extended to that minus ring. The element is the sharp involution of
the actual smoothed Stickelberger word. The admissibility and normalization
dictionary is in `DasguptaKakdeLiteral` and `BrumerStarkTheta`; passage to
the bounded primary dual and the cyclic polynomial presentation is proved
separately and is not part of this external assumption. -/
axiom dasguptaKakde {ℓ b : ℕ} [New.ThePrime ℓ] [Fact (ℓ ≠ 2)]
    {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
    [Algebra E New.Ω] [New.HasUnitSubStar E]
    (D : New.OddPart.SelmerLayer.LayerRibetDatum (p := ℓ) (E := E) (b := b)) :
    ERH.LiteratureInputs.DK13LayerStatement D

end External
