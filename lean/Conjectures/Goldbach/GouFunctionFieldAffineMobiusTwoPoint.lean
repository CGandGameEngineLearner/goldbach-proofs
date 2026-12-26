import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSOfficialPublishedLiteral

/- Adapted from the verified GouFunctionFieldGoldbach modules AstraQuarticTransport,
AstraGWXBudget, AstraCubicBound and GWXMain. Use the estimate in AstraPencil.sharp
directly in the matrix graph argument and in both Betti number bounds. -/

section
open CategoryTheory AlgebraicGeometry AstraGWX AstraHermite MvPolynomial
open scoped MonoidalCategory
namespace AstraElim
noncomputable section
def CubicsPairSharp (k : Type) [Field k] [IsAlgClosed k] (N : ℕ) : Prop :=
  ∀ p : R k N, p.totalDegree ≤ 3 → SmoothOfRelativeDimension (N-1) (hyp p) →
    AstraK2.weight k (hyp p) (𝟙_ _) (3*3^N)
end
end AstraElim
namespace AstraMatrix
noncomputable section

variable {k I : Type} [Field k] [IsAlgClosed k] [Fintype I] [DecidableEq I] {n c : ℕ}
    (M : Matrix I I (R k n)) (b : I → k) (h : regular M (C ∘ b))
    (U : (aff k (Fin n)).Opens) (d : ∀ x : PrimeSpectrum (R k n), x ∈ U ↔ M.det ∉ x.asIdeal)
include h d in
set_option maxHeartbeats 1400000 in
theorem graphBudgetPairSharp [Nonempty I] (hc : Fintype.card I = c) (hM : ∀ i j, (M i j).totalDegree ≤ 1)
    (hn : (2:k) ≠ 0) (hk : AstraElim.CubicsPairSharp k (n+2*c)) :
    ∃ (i : (U : Scheme) ⟶ aff k (Fin (n+c))) (_ : IsClosedImmersion i),
     U.ι ≫ aC k (Fin n) = i ≫ aC k (Fin (n+c)) ∧ ∀ S : Finset ℤ,
      ∏ q ∈ S, AstraK2.openCard k (n+c) (complement i) (q+1) ≤ 2^(3*3^(2*(n+c)-n)) := by
  cases c with
  | zero => exact (Fintype.card_pos.ne' hc).elim
  | succ s =>
    let e : I ≃ Fin (s+1) := Fintype.equivFinOfCardEq hc
    let i := embed M b e h U d
    refine ⟨i,inferInstance,(overK M b e h U d).symm,?_⟩
    intro S
    have he := cutEq M b e h U d
    rw [show 2*(n+(s+1))-n = n+(s+1)+(s+1) by omega]
    refine AstraElim.cubicBound (Q M b e) _ he hn ?_ S
    rw [show n+2*(s+1) = n+(s+1)+(s+1) by omega] at hk
    exact hk _ (AstraElim.degree _ (quadratic M b e hM)) (AstraElim.smoothCubic _ _ he)

end
end AstraMatrix

end

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraElim
namespace AstraPencil
noncomputable section

set_option maxHeartbeats 1600000 in
theorem cubicsPairSharp (hl : Low) (hc : Control) (ht : TopZero) (hs : Slice)
    (k : Type) [Field k] [IsAlgClosed k] (hn : (2:k) ≠ 0) (n : ℕ) :
    CubicsPairSharp k (n+1) := by
  intro p hp hsm
  exact ⟨finiteHyp p hn, sharp hl hc ht hs n p hn hp hsm⟩

end
end AstraPencil
end

section
open CategoryTheory AlgebraicGeometry AstraHermite Polynomial AstraBez
namespace AstraGWX
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0) (hpos : ∀ i, 0 < (b i).natDegree)

include hpos in
set_option maxHeartbeats 1800000 in
theorem bezoutBoundPairSharp (hr : ∑ i, (b i).natDegree = r)
    (hn : (2:k) ≠ 0) (hk : AstraElim.CubicsPairSharp k (L+2*(2*r-s+D.natDegree))) :
    ∃ (n : ℕ), n = L+(2*r-s+D.natDegree) ∧
      ∃ (i : (((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD)) : Scheme) ⟶ aff k (Fin n)) (_ : IsClosedImmersion i),
        ((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD)).ι ≫ aC k (Fin L) = i ≫ aC k (Fin n) ∧ ∀ S : Finset ℤ,
         ∏ q ∈ S, AstraK2.openCard k n (complement i) (q+1) ≤ 2^(3*3^(2*n-L)) := by
  let i₀ : Fin s := ⟨0,hs⟩
  have : Nonempty (Idx b D) := ⟨Sum.inl ⟨i₀,⟨0,(by change 0 < 2 * (b i₀).natDegree - 1; have hi := hpos i₀; omega)⟩⟩⟩
  refine ⟨_,rfl,AstraMatrix.graphBudgetPairSharp (M L a b D hs hpos) (e b D) ?_ _ ?_ ?_
    (degree_M L a b D hs hpos hD) hn hk⟩
  · intro Ω _ _ φ x hx
    exact det_of_solution (L := L) (a := a) (b := b) (D := D) (hs := hs) (hpos := hpos) (φ := φ) (hb := hb) (hdeg := hdeg) (hD := hD) x hx
  · exact mem_iff L r a b D hs hb hdeg hD hpos
  · rw [card_idx b D hpos,hr]

end
end AstraGWX

end

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

theorem cubic_reductionPairSharp {ι : Type*} {S : Finset ι} {b u v t : ι → ℕ} {H : ℕ}
    (hb : ∀ i ∈ S, 2 ^ b i ≤ (u i)^2)
    (hu : ∀ i ∈ S, u i ≤ v i * t i)
    (hv : ∏ i ∈ S, v i ≤ 2)
    (ht : ∏ i ∈ S, t i ≤ 2^(3*3^H)) :
    ∑ i ∈ S, b i ≤ (1+3*3^H)*2 := by
  apply sum_bound hb
  rw [pow_add,pow_one]
  apply (Finset.prod_le_prod₀ (fun i _ => Nat.zero_le _) hu).trans
  rw [Finset.prod_mul_distrib]
  exact Nat.mul_le_mul hv ht

variable {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)

set_option maxHeartbeats 2000000 in
theorem totalOfCubicsPairSharp (hn : (2:k) ≠ 0) (hpos : ∀ i, 0 < (b i).natDegree)
    (hr : ∑ i, (b i).natDegree = r)
    (hc : AstraElim.CubicsPairSharp k (L + 2*(2*r-s+D.natDegree)))
    (h : ∀ q : ℤ, SmallU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q)
    (ho : ∀ (n : ℕ) (q : ℤ) (P : (aff k (Fin n)).Opens), OpenFinite k n q P) :
    ∃ (h : ∀ i : ℤ, SmallU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) i)
      (c : ∀ i : ℤ, SmallU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) ((W (L,r) a b D hs hb hdeg hD)).ι)) i),
    ∀ S : Finset ℤ,
      (∑ i ∈ S, bU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) i (h i)) ≤ 1 + 3 * 3^(L + 2*(2*r-s+D.natDegree)) ∧
      (∑ i ∈ S, bU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) ((W (L,r) a b D hs hb hdeg hD)).ι)) i (c i)) ≤ (1 + 3 * 3^(L + 2*(2*r-s+D.natDegree))) * 2 := by
  obtain ⟨n,en,i,hi,he,ht⟩ := bezoutBoundPairSharp L r a b D hs hb hdeg hD hpos hr hn hc
  let v := fun q : ℤ => if q = 2*(n:ℤ) then 2 else (1 : ℕ)
  let t := fun q : ℤ => openCard k n (complement i) (q+1)
  have hu : ∀ q : ℤ, bareCard k L r (W (L,r) a b D hs hb hdeg hD) q ≤ v q * t q := fun q => embedBoundOfFinite k L r (W (L,r) a b D hs hb hdeg hD) n i he hn q (ho _ _ _)
  choose c e using fun q => gwxBettiOfSmall L r a b D hs hb hdeg hD hn q (h q)
  refine ⟨h,c,?_⟩
  intro S
  have hv : ∏ q ∈ S, v q ≤ 2 := ambientProduct n S
  have ht' : ∏ q ∈ S, t q ≤ 2^(3*3^(L+2*(2*r-s+D.natDegree))) := by
    rw [← show 2*n-L = L + 2*(2*r-s+D.natDegree) by omega]
    exact ht S
  refine ⟨?_,cubic_reductionPairSharp (fun q _ => e q) (fun q _ => hu q) hv ht'⟩
  have hm : ∀ q ∈ S, 2 ^ bU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q (h q) ≤ v q * t q :=
    fun q _ => (AstraMod.Family.rationalBound k (aC k (Fin L)) q
      (slice k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme))) (h q)).trans (hu q)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← Finset.prod_pow_eq_pow_sum,pow_add,pow_one]
  apply (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) hm).trans
  rw [Finset.prod_mul_distrib]
  exact Nat.mul_le_mul hv ht'

end
end AstraK2
end

/- Adapted from the verified GouFunctionFieldGoldbach modules GWXMain
and AstraSOfficialPublishedLiteral. Keep the sharper cubic bound through
the final rank estimate. The original actualHighAndRank supplies the
growth comparison for the very same cohomology groups. -/

section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)

set_option maxHeartbeats 2000000 in
theorem totalFromSlicePairSharp (hn : (2:k) ≠ 0) (hL : 0 < L) (hpos : ∀ i, 0 < (b i).natDegree)
    (hr : ∑ i, (b i).natDegree = r) :
    ∃ (h : ∀ i : ℤ, SmallU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) i)
      (c : ∀ i : ℤ, SmallU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) ((W (L,r) a b D hs hb hdeg hD)).ι)) i),
    ∀ S : Finset ℤ,
      (∑ i ∈ S, bU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) i (h i)) ≤ 1 + 3 * 3^(L + 2*(2*r-s+D.natDegree)) ∧
      (∑ i ∈ S, bU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) ((W (L,r) a b D hs hb hdeg hD)).ι)) i (c i)) ≤ (1 + 3 * 3^(L + 2*(2*r-s+D.natDegree))) * 2 := by
  have hc := AstraPencil.cubicsPairSharp AstraPencil.unconditionalLow
    (AstraPencil.control AstraPencil.familyLow AstraQuarticPencil.pencilGood)
    AstraPencil.topZero AstraHyper.sliced k hn (L + 2*(2*r-s+D.natDegree)-1)
  rw [Nat.sub_add_cancel (show 1 ≤ L + 2*(2*r-s+D.natDegree) by omega)] at hc
  exact totalOfCubicsPairSharp L r a b D hs hb hdeg hD hn hpos hr hc
    (smallU k L r (W (L,r) a b D hs hb hdeg hD) hn) (fun n q P => finiteOpen k n hn q P)

end
end AstraK2
end

end

section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section

open PolynomialGoldbach PolynomialGoldbach.Balance AstraLane AstraOdd
open AstraPower AstraUCT AstraMod AstraMod.Family
section Input
variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packetMinimalPairSharp (ho : Odd (Fintype.card k)) (hL : 8 ≤ L)
    (ha : ∀ t, a t ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (hdet : ∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = D)
    (hr : (∑ t, (b t).natDegree) = r) {hn : (2:k) ≠ 0}
    {ι : PadicAlgCl 2 →+* ℂ} (h : TraceAndWeights L r a b D hs hb hd hD ι hn) :
    ∃ β : ℕ, β ≤ (1 + 3 * 3^(L + 2*(2*r-s+D.natDegree))) * 2 ∧
      |deviation L r a b D hs hb hd hD| ≤ (β : ℝ) *
        (Fintype.card k : ℝ)^((L : ℝ) - ((L/2-5 : ℕ) : ℝ) / 2) := by
  obtain ⟨u,z,_,inc,hv,_,_,rz⟩ :=
    actualHighAndRank L r a b D hs hb hd hD ho hL ha hcop hdet hr hn
  have hn' : (2:((AlgebraicClosure k))) ≠ 0 := by simpa only [map_ofNat,map_zero] using (((algebraMap k ((AlgebraicClosure k))))).injective.ne hn
  let A := actual (pickU L r a b D hs hb hd hD) u
  let B := actual ((pickZ L r a b D hs hb hd hD) hn) z
  obtain ⟨gl,hw⟩ := h u z
  have est := estimateResidual (ι:=ι) (q:=Fintype.card k) (L:=L) (c:=L/2-5)
    A B ((Finset.Icc (0 : ℤ) (2 * L : ℤ))) Fintype.card_pos gl inc (fun i hi hh => (hv i hi hh).1) hw
  refine ⟨∑ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), (AstraDiff.b (B i) - AstraDiff.b (A i)), ?_, ?_⟩
  · have hpos : ∀ i, 0 < (b i).natDegree := by
      intro i
      have h := (hd i).resolve_left (ha i)
      omega
    obtain ⟨_,w,hz⟩ := totalFromSlicePairSharp L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs
      (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd)
      (Polynomial.map_ne_zero hD) hn' (by omega)
      (fun i => by simpa only [natDegree_map_eq_of_injective (((algebraMap k ((AlgebraicClosure k))))).injective] using hpos i)
      (by simpa only [natDegree_map_eq_of_injective (((algebraMap k ((AlgebraicClosure k))))).injective] using hr)
    have bd := (hz ((Finset.Icc (0 : ℤ) (2 * L : ℤ)))).2
    rw [natDegree_map_eq_of_injective (((algebraMap k ((AlgebraicClosure k))))).injective] at bd
    refine (Finset.sum_le_sum fun i hi => ?_).trans bd
    exact (Nat.sub_le _ _).trans (growthToCover L r a b D hs hb hd hD i _ (rz i hi) (w i)).le
  · rw [pcGeo,pcGeo] at est
    exact est

end Input
end
end AstraG12
end
end

namespace AffinePairSavings

theorem sharpCost (q L r s e β : ℕ) (hq : 1 ≤ q) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hb : β ≤ (1 + 3 * 3^(L + 2*(2*r-s+e))) * 2) :
    (β : ℝ) * (q : ℝ)^((L : ℝ) - ((L/2-5 : ℕ) : ℝ) / 2) ≤
      (10 : ℝ) ^ (L + 2 * r + e + 1) * (q : ℝ) ^ (3 * (L : ℝ) / 4 + 3) := by
  let m := L + 2 * r + e
  have de : L + 2 * (2*r-s+e) < 2 * m := by unfold m; omega
  have hp : 3 ^ (L + 2 * (2*r-s+e)) ≤ 10 ^ m := by
    calc
      _ ≤ (3 : ℕ) ^ (2 * m) := Nat.pow_le_pow_right (by decide) de.le
      _ = (3 ^ 2 : ℕ) ^ m := pow_mul _ _ _
      _ ≤ (10 : ℕ) ^ m := Nat.pow_le_pow_left (by decide) _
  have coeff : β ≤ 10 ^ (m+1) := by
    rw [pow_succ]
    have h₁ : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by decide)
    omega
  have floor : L ≤ 2 * (L / 2 - 5) + 11 := by omega
  have bound : (L : ℝ) ≤ 2 * ((L / 2 - 5 : ℕ) : ℝ) + 11 := by exact_mod_cast floor
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact_mod_cast coeff
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by linarith)

theorem trivialCost (q L r e : ℕ) (hq : 1 ≤ q) (hL : L ≤ 12) :
    (q : ℝ)^L ≤ (10 : ℝ) ^ (L + 2 * r + e + 1) *
      (q : ℝ) ^ (3 * (L : ℝ) / 4 + 3) := by
  have bound : (L : ℝ) ≤ 12 := by exact_mod_cast hL
  calc
    _ = (q : ℝ) ^ (L : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (q : ℝ) ^ (3 * (L : ℝ) / 4 + 3) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by linarith)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

end AffinePairSavings

namespace AffinePairSavings
open Polynomial PolynomialGoldbach
open scoped Classical

/-- The geometric part bounds the product sum once the coefficient space
has dimension at least eight. -/
def High : Prop :=
  ∀ (k : Type) [Field k] [Fintype k], Odd (Fintype.card k) →
  ∀ (L r s : ℕ) (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s),
    8 ≤ L → 1 ≤ r → D ≠ 0 →
    (∀ t, a t ≠ 0) → (∀ t, (b t).Monic) →
    (∀ t, (a t).natDegree + L ≤ (b t).natDegree) →
    (∀ t, IsCoprime (a t) (b t)) →
    (∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = D) →
    (∑ t, (b t).natDegree) = r →
    |AstraPellet.muSum L a b D hs| ≤
      (10 : ℝ) ^ (L + 2*r + D.natDegree + 1) *
        (Fintype.card k : ℝ) ^ (3 * (L : ℝ) / 4 + 3)

theorem allDimensions (bound : High)
    (k : Type) [Field k] [Fintype k] (ho : Odd (Fintype.card k))
    (L r s : ℕ) (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hr : 1 ≤ r) (hD : D ≠ 0)
    (ha : ∀ t, a t ≠ 0) (hb : ∀ t, (b t).Monic)
    (hd : ∀ t, (a t).natDegree + L ≤ (b t).natDegree)
    (hc : ∀ t, IsCoprime (a t) (b t))
    (he : ∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = D)
    (ht : (∑ t, (b t).natDegree) = r) :
    |AstraPellet.muSum L a b D hs| ≤
      (10 : ℝ) ^ (L + 2*r + D.natDegree + 1) *
        (Fintype.card k : ℝ) ^ (3 * (L : ℝ) / 4 + 3) := by
  by_cases hL : 8 ≤ L
  · exact bound k ho L r s a b D hs hL hr hD ha hb hd hc he ht
  refine le_trans ?_ (trivialCost _ L r _ Fintype.card_pos (by omega))
  unfold AstraPellet.muSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _w ∈ polyDegLt k L, (1:ℝ) := by
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs
      · rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_polyMu_le_one _)
      · simp
    _ = _ := by simp [card_polyDegLt]

end AffinePairSavings

namespace AffinePairSavings
open Polynomial PolynomialGoldbach AstraOdd
open scoped Classical

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem highBound : High := by
  intro k _ _ ho L r s a b D hs hL hr hD ha hm hd hc he ht
  have hn : (2:k) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_of_odd_card ho)
  have h₁ : ∀ i, b i ≠ 0 := fun i => (hm i).ne_zero
  have h₂ : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree :=
    fun i => Or.inr (hd i)
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hw := AstraG12.traceAndWeightsNative L r a b D hs h₁ h₂ hD ι hn ho hL ha hc he ht
  obtain ⟨β, hβ, hsum⟩ :=
    AstraG12.packetMinimalPairSharp L r a b D hs h₁ h₂ hD ho hL ha hc he ht hw
  rw [AstraPellet.abs_monic L r a b D hs h₁ h₂ hD ho hm]
  exact hsum.trans (sharpCost _ L r s D.natDegree β Fintype.card_pos hs hr hβ)

end AffinePairSavings

theorem Conjectures.Goldbach.GouFunctionFieldAffineMobiusTwoPoint : (by
  classical
  exact
    ∀ (F : Type) [Field F] [Fintype F],
      let q : ℝ := Fintype.card F
      Odd (Fintype.card F) →
      let low := fun (L : ℕ) (c : Fin L → F) =>
        ∑ i : Fin L, Polynomial.monomial i.val (c i)
      let μ := fun f : Polynomial F => (UniqueFactorizationMonoid.moebius f : ℝ)
      ∀ (L : ℕ) (a₁ b₁ a₂ b₂ D : Polynomial F), 1 ≤ L →
        a₁ ≠ 0 → a₂ ≠ 0 → D ≠ 0 →
        b₁.Monic → b₂.Monic →
        a₁.natDegree + L ≤ b₁.natDegree →
        a₂.natDegree + L ≤ b₂.natDegree →
        IsCoprime a₁ a₂ → IsCoprime (a₁ * a₂) D → a₁ * b₂ - a₂ * b₁ = D →
        |∑ c : Fin L → F,
          let f₁ := a₁ * low L c + b₁
          let f₂ := a₂ * low L c + b₂
          if IsCoprime f₁ D ∧ IsCoprime f₂ D then μ f₁ * μ f₂ else 0| ≤
          (10 : ℝ) ^ (L + 2 * (b₁.natDegree + b₂.natDegree) + D.natDegree + 1) *
            q ^ (3 * (L : ℝ) / 4 + 3)) := by
  classical
  intro k _ _ q ho low μ L a₁ b₁ a₂ b₂ D hL ha₁ ha₂ hD hb₁ hb₂ hd₁ hd₂ _hc hcD he
  have hc₁ : IsCoprime a₁ b₁ := by
    obtain ⟨u,v,hu⟩ := hcD.of_mul_left_left
    exact ⟨u+v*b₂, -v*a₂, by linear_combination hu + v * he⟩
  have hc₂ : IsCoprime a₂ b₂ := by
    obtain ⟨u,v,hu⟩ := hcD.of_mul_left_right
    exact ⟨u-v*b₁, v*a₁, by linear_combination hu + v * he⟩
  let A : Fin 2 → Polynomial k := ![a₁,a₂]
  let B : Fin 2 → Polynomial k := ![b₁,b₂]
  have h := AffinePairSavings.allDimensions AffinePairSavings.highBound k ho L (b₁.natDegree+b₂.natDegree) 2 A B D
    (by decide) (by omega) hD
    (by rw [Fin.forall_fin_two]; exact ⟨ha₁,ha₂⟩)
    (by rw [Fin.forall_fin_two]; exact ⟨hb₁,hb₂⟩)
    (by rw [Fin.forall_fin_two]; exact ⟨hd₁,hd₂⟩)
    (by rw [Fin.forall_fin_two]; exact ⟨hc₁,hc₂⟩)
    (by rw [Fin.forall_fin_two]; exact ⟨fun ht => False.elim (ht rfl), fun _ => he⟩)
    (by rw [Fin.sum_univ_two]; rfl)
  rw [← AstraPellet.two L D A B he hcD] at h
  let g := fun w : Polynomial k =>
    if IsCoprime (a₁*w+b₁) D ∧ IsCoprime (a₂*w+b₂) D then μ (a₁*w+b₁) * μ (a₂*w+b₂) else 0
  change |∑ c : Fin L → k, g (PolynomialGoldbach.polyOfCoeffs c)| ≤ _
  rw [← PolynomialGoldbach.sum_polyDegLt_eq_sum_fin L g]
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  refine Finset.sum_congr rfl fun w hw => ?_
  change g w = if IsCoprime (a₁*w+b₁) D ∧ IsCoprime (a₂*w+b₂) D then
    PolynomialGoldbach.polyMu (a₁*w+b₁) * PolynomialGoldbach.polyMu (a₂*w+b₂) else 0
  rw [PolynomialGoldbach.polyMu_eq_moebius_of_monic
    ((PolynomialGoldbach.monic_affine_iff hd₁ hw).mpr hb₁),
    PolynomialGoldbach.polyMu_eq_moebius_of_monic
    ((PolynomialGoldbach.monic_affine_iff hd₂ hw).mpr hb₂)]
