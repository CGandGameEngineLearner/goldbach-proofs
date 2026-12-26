import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSOfficialPublishedLiteral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The verified GouFunctionFieldGoldbach proof supplies the following ingredients.
AstraQuarticTransport proves AstraPencil.sharp *before* relaxing the weight
in AstraPencil.cubics.  We keep its smaller bound through the linear-system
embedding of AstraGWXBudget and the ambient-space comparison of GWXMain.
The rank and trace inputs come from AstraSOfficialPublishedLiteral.
All geometric statements below concern the open set and its double cover
already constructed in those modules.
-/

section
open CategoryTheory AlgebraicGeometry AstraGWX AstraHermite AstraElim
open scoped MonoidalCategory

namespace AstraPencil

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem sharpWeight {k : Type} [Field k] [IsAlgClosed k] {N : ℕ}
    (hN : 0 < N) (p : R k N) (hn : (2:k) ≠ 0)
    (hp : p.totalDegree ≤ 3) (hsm : SmoothOfRelativeDimension (N-1) (hyp p)) :
    AstraK2.weight k (hyp p) (𝟙_ _) (3*3^N) := by
  cases N with
  | zero => omega
  | succ n =>
    exact ⟨finiteHyp p hn, sharp (low familyLow)
      (control familyLow AstraQuarticPencil.pencilGood) topZero AstraHyper.sliced n p hn hp hsm⟩

end AstraPencil
end

section
open CategoryTheory AlgebraicGeometry AstraGWX AstraHermite MvPolynomial
open scoped MonoidalCategory

namespace AstraMatrix

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem sharpGraph {k I : Type} [Field k] [IsAlgClosed k] [Fintype I]
    [DecidableEq I] [Nonempty I] {n c : ℕ}
    (M : Matrix I I (R k n)) (b : I → k) (h : regular M (C ∘ b))
    (U : (aff k (Fin n)).Opens) (d : ∀ x : PrimeSpectrum (R k n), x ∈ U ↔ M.det ∉ x.asIdeal)
    (hc : Fintype.card I = c) (hM : ∀ i j, (M i j).totalDegree ≤ 1)
    (hn : (2:k) ≠ 0) :
    ∃ (i : (U : Scheme) ⟶ aff k (Fin (n+c))) (_ : IsClosedImmersion i),
      U.ι ≫ aC k (Fin n) = i ≫ aC k (Fin (n+c)) ∧
        ∀ S : Finset ℤ, ∏ q ∈ S, AstraK2.openCard k (n+c) (complement i) (q+1) ≤
          2^(3*3^(n+c+c)) := by
  cases c with
  | zero => exact (Fintype.card_pos.ne' hc).elim
  | succ s =>
    let e : I ≃ Fin (s+1) := Fintype.equivFinOfCardEq hc
    have he := cutEq M b e h U d
    refine ⟨embed M b e h U d, inferInstance, (overK M b e h U d).symm, ?_⟩
    intro S
    refine AstraElim.cubicBound (Q M b e) _ he hn ?_ S
    exact AstraPencil.sharpWeight (N := n+(s+1)+(s+1)) (by omega)
      (AstraElim.cubic (Q M b e)) hn (AstraElim.degree _ (quadratic M b e hM))
      (AstraElim.smoothCubic _ _ he)

end AstraMatrix
end

section
open CategoryTheory AlgebraicGeometry AstraHermite Polynomial AstraBez
namespace AstraGWX

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem sharpEmbedding {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0) (hpos : ∀ i, 0 < (b i).natDegree)
    (hr : ∑ i, (b i).natDegree = r) (hn : (2:k) ≠ 0) :
    ∃ (i : (((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD)) : Scheme) ⟶
        aff k (Fin (L+(2*r-s+D.natDegree)))) (_ : IsClosedImmersion i),
      (zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD).ι ≫ aC k (Fin L) =
        i ≫ aC k (Fin (L+(2*r-s+D.natDegree))) ∧
      ∀ S : Finset ℤ, ∏ q ∈ S, AstraK2.openCard k (L+(2*r-s+D.natDegree))
        (complement i) (q+1) ≤ 2^(3*3^(L+2*(2*r-s+D.natDegree))) := by
  let i₀ : Fin s := ⟨0,hs⟩
  have : Nonempty (Idx b D) := ⟨Sum.inl ⟨i₀,⟨0,by
    change 0 < 2 * (b i₀).natDegree - 1
    have := hpos i₀
    omega⟩⟩⟩
  rw [show L+2*(2*r-s+D.natDegree) =
      L+(2*r-s+D.natDegree)+(2*r-s+D.natDegree) by omega]
  refine AstraMatrix.sharpGraph (n := L) (c := 2*r-s+D.natDegree)
    (M L a b D hs hpos) (e b D) ?_ _ ?_ ?_
    (degree_M L a b D hs hpos hD) hn
  · intro Ω _ _ φ x hx
    exact det_of_solution (L := L) (a := a) (b := b) (D := D) (hs := hs) (hpos := hpos)
      (φ := φ) (hb := hb) (hdeg := hd) (hD := hD) x hx
  · exact mem_iff L r a b D hs hb hd hD hpos
  · rw [card_idx b D hpos,hr]

end AstraGWX
end

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family Polynomial
namespace AstraK2

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
private theorem sharpCover {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0) (hn : (2:k) ≠ 0) (hpos : ∀ i, 0 < (b i).natDegree)
    (hr : (∑ i, (b i).natDegree) = r) (S : Finset ℤ) :
    ∃ (c : ∀ i : ℤ, SmallU k L r (W (L,r) a b D hs hb hd hD)
        (cover (π (disc L r a b) (W (L,r) a b D hs hb hd hD).ι)) i),
      (∑ i ∈ S, bU k L r (W (L,r) a b D hs hb hd hD)
        (cover (π (disc L r a b) (W (L,r) a b D hs hb hd hD).ι)) i (c i)) ≤
      (1 + 3*3^(L+2*(2*r-s+D.natDegree))) * 2 := by
  obtain ⟨i, hi, hmap, ht⟩ := sharpEmbedding L r a b D hs hb hd hD hpos hr hn
  let n := L+(2*r-s+D.natDegree)
  let v := fun q : ℤ => if q = 2*(n:ℤ) then 2 else (1 : ℕ)
  let t := fun q : ℤ => openCard k n (complement i) (q+1)
  have hu (q : ℤ) : bareCard k L r (W (L,r) a b D hs hb hd hD) q ≤ v q * t q :=
    embedBoundOfFinite k L r (W (L,r) a b D hs hb hd hD) n i hmap hn q
      (finiteOpen k n hn (q+1) (complement i))
  choose c e using fun q => gwxBetti L r a b D hs hb hd hD hn q
  refine ⟨c,AstraK2.sum_bound (S := S) (u := bareCard k L r (W (L,r) a b D hs hb hd hD))
    (B := 1 + 3*3^(L+2*(2*r-s+D.natDegree))) (fun q _ => e q) ?_⟩
  rw [pow_add,pow_one]
  apply (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun q _ => hu q)).trans
  rw [Finset.prod_mul_distrib]
  exact Nat.mul_le_mul (ambientProduct n S) (ht S)

end AstraK2
end

section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
open PolynomialGoldbach PolynomialGoldbach.Balance AstraLane AstraOdd
open AstraPower AstraUCT AstraMod AstraMod.Family

namespace AstraG12

/- The trace estimate with the original sharp cubic comparison retained. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem sharpPacket {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0) (ho : Odd (Fintype.card k)) (hL : 8 ≤ L)
    (ha : ∀ t, a t ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (hdet : ∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = D)
    (hr : (∑ t, (b t).natDegree) = r) :
    ∃ β : ℕ, β ≤ (1 + 3 * 3^(L + 2*(2*r-s+D.natDegree))) * 2 ∧
      |deviation L r a b D hs hb hd hD| ≤ (β : ℝ) *
        (Fintype.card k : ℝ)^((L : ℝ) - ((L/2-5 : ℕ) : ℝ) / 2) := by
  have hn : (2:k) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_of_odd_card ho)
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨u,z,_,inc,hv,_,_,rz⟩ :=
    actualHighAndRank L r a b D hs hb hd hD ho hL ha hcop hdet hr hn
  let A := actual (pickU L r a b D hs hb hd hD) u
  let B := actual ((pickZ L r a b D hs hb hd hD) hn) z
  let S := Finset.Icc (0:ℤ) (2 * L : ℤ)
  obtain ⟨gl,hw⟩ :=
    traceAndWeightsNative L r a b D hs hb hd hD ι hn ho hL ha hcop hdet hr u z
  have est := estimateResidual (ι:=ι) (q:=Fintype.card k) (L:=L) (c:=L/2-5)
    A B S Fintype.card_pos gl inc (fun i hi h => (hv i hi h).1) hw
  refine ⟨∑ i ∈ S, (AstraDiff.b (B i) - AstraDiff.b (A i)), ?_, ?_⟩
  · have hn' : (2:AlgebraicClosure k) ≠ 0 := by
      simpa only [map_ofNat,map_zero] using (algebraMap k (AlgebraicClosure k)).injective.ne hn
    have hpos (i : Fin s) : 0 < (b i).natDegree := by
      have := (hd i).resolve_left (ha i)
      omega
    obtain ⟨w,hw'⟩ := sharpCover L r
      (fun i => (a i).map (algebraMap k (AlgebraicClosure k)))
      (fun i => (b i).map (algebraMap k (AlgebraicClosure k)))
      (D.map (algebraMap k (AlgebraicClosure k))) hs
      (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd)
      (Polynomial.map_ne_zero hD) hn'
      (fun i => by simpa only [natDegree_map_eq_of_injective (algebraMap k (AlgebraicClosure k)).injective] using hpos i)
      (by simpa only [natDegree_map_eq_of_injective (algebraMap k (AlgebraicClosure k)).injective] using hr) S
    rw [natDegree_map_eq_of_injective (algebraMap k (AlgebraicClosure k)).injective] at hw'
    refine (Finset.sum_le_sum fun i hi => ?_).trans hw'
    exact (Nat.sub_le _ _).trans
      (growthToCover L r a b D hs hb hd hD i _ (rz i hi) (w i)).le
  · rw [pcGeo,pcGeo] at est
    exact est

end AstraG12
end

namespace NianGou

lemma budget {L r s d β : ℕ}
    (hβ : β ≤ (1 + 3 * 3^(L + 2*(2*r-s+d))) * 2) :
    β ≤ 10^(L+2*r+d+1) := by
  let A := L+2*r+d
  have he : L + 2*(2*r-s+d) ≤ 2*A := by unfold A; omega
  have ht : 3^(L + 2*(2*r-s+d)) ≤ 10^A := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 3) he).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  change β ≤ 10^(A+1)
  rw [pow_succ]
  have hh : 0 < 10^A := Nat.pow_pos (by decide)
  omega

lemma transfer {L r s d β : ℕ} {q x : ℝ} (hq : 1 ≤ q)
    (hβ : β ≤ (1 + 3 * 3^(L + 2*(2*r-s+d))) * 2)
    (hx : |x| ≤ (β : ℝ) * q ^ ((L : ℝ) - ((L/2-5 : ℕ) : ℝ) / 2)) :
    |x| ≤ (10:ℝ)^(L+2*r+d+1) * q ^ (3*(L:ℝ)/4+3) := by
  have h : (L:ℝ) ≤ 2 * ((L/2-5 : ℕ) : ℝ) + 12 := by
    exact_mod_cast (show L ≤ 2*(L/2-5)+12 by omega)
  exact hx.trans (mul_le_mul (by exact_mod_cast budget hβ)
    (Real.rpow_le_rpow_of_exponent_le hq (by linarith only [h])) (by positivity) (by positivity))

lemma small {F : Type} [Fintype F] [Nonempty F] {L : ℕ} (hL : L ≤ 12)
    (m : ℕ) (f : (Fin L → F) → ℝ) (hf : ∀ c, |f c| ≤ 1) :
    |∑ c, f c| ≤ (10:ℝ)^m * (Fintype.card F : ℝ) ^ (3*(L:ℝ)/4+3) := by
  classical
  have hq : (1:ℝ) ≤ Fintype.card F := by
    exact_mod_cast (show 1 ≤ Fintype.card F from Fintype.card_pos)
  have hl : (L:ℝ) ≤ 12 := by exact_mod_cast hL
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun c _ => hf c)).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow]
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_le hq (by linarith only [hl] :
    (L:ℝ) ≤ 3*L/4+3)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

end NianGou

namespace GouBridge
open Polynomial PolynomialGoldbach
open scoped Classical
variable {F : Type} [Field F] [Fintype F]

theorem one (L : ℕ) (a b D : F[X]) (hm : b.Monic)
    (hd : a.natDegree + L ≤ b.natDegree) :
    (∑ c : Fin L → F,
      let f := a * (∑ i : Fin L, Polynomial.monomial i.val (c i)) + b
      if IsCoprime f D then (UniqueFactorizationMonoid.moebius f : ℝ) else 0) =
    ∑ w ∈ polyDegLt F L,
      if IsCoprime (a*w+b) D then polyMu (a*w+b) else 0 := by
  let g (w : F[X]) : ℝ :=
    if IsCoprime (a*w+b) D then (UniqueFactorizationMonoid.moebius (a*w+b) : ℝ) else 0
  refine (sum_polyDegLt_eq_sum_fin L g).symm.trans ?_
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [g, polyMu_eq_moebius_of_monic ((monic_affine_iff hd hw).mpr hm)]

end GouBridge

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
theorem Conjectures.Goldbach.GouFunctionFieldAffineMobiusOnePoint : (by
  classical
  exact
    ∀ (F : Type) [Field F] [Fintype F],
      let q : ℝ := Fintype.card F
      Odd (Fintype.card F) →
      let low := fun (L : ℕ) (c : Fin L → F) =>
        ∑ i : Fin L, Polynomial.monomial i.val (c i)
      let μ := fun f : Polynomial F => (UniqueFactorizationMonoid.moebius f : ℝ)
      ∀ (L : ℕ) (a b D : Polynomial F), 1 ≤ L → a ≠ 0 → D ≠ 0 →
        b.Monic → a.natDegree + L ≤ b.natDegree → IsCoprime a b →
        |∑ c : Fin L → F,
          let f := a * low L c + b
          if IsCoprime f D then μ f else 0| ≤
          (10 : ℝ) ^ (L + 2 * b.natDegree + D.natDegree + 1) *
            q ^ (3 * (L : ℝ) / 4 + 3)) := by
  classical
  intro F _ _ q ho low μ L a b D _ ha hD hm hd hc
  have hf := GouBridge.one L a b D hm hd
  refine (congrArg (fun x : ℝ => |x|) hf).le.trans ?_
  by_cases hshort : L ≤ 12
  · rw [PolynomialGoldbach.sum_polyDegLt_eq_sum_fin]
    refine NianGou.small hshort _ _ ?_
    intro c
    split
    · exact PolynomialGoldbach.abs_polyMu_le_one _
    · simp
  let A : Fin 1 → Polynomial F := fun _ => a
  let B : Fin 1 → Polynomial F := fun _ => b
  have hb : ∀ i, B i ≠ 0 := fun _ => hm.ne_zero
  have hg : ∀ i, A i = 0 ∨ (A i).natDegree + L ≤ (B i).natDegree := fun _ => Or.inr hd
  have he : ∀ i : Fin 1, i ≠ ⟨0,le_refl 1⟩ → A ⟨0,le_refl 1⟩ * B i - A i * B ⟨0,le_refl 1⟩ = D :=
    fun _ h => (h (Subsingleton.elim _ _)).elim
  have hr : (∑ i, (B i).natDegree) = b.natDegree := by rw [Fin.sum_univ_one]
  obtain ⟨β,hβ,hdev⟩ := AstraG12.sharpPacket L b.natDegree A B D (le_refl 1) hb hg hD ho
    (by omega) (fun _ => ha) (fun _ => hc) he hr
  have hq : (1:ℝ) ≤ Fintype.card F := by
    exact_mod_cast (show 1 ≤ Fintype.card F from Fintype.card_pos)
  have ht := AstraPellet.one L D A B
  exact (congrArg (fun x : ℝ => |x|) ht).le.trans
    ((AstraPellet.abs_schemeCount L b.natDegree A B D (le_refl 1) hb hg hD ho).trans
      (NianGou.transfer hq hβ hdev))
