import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarErrorSum

open Conjectures.Bsd
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular

namespace DyadicAction

variable {S X Y : Type}

lemma smallMul {k m : ℕ} {a d : ℚ} (ha : Small k a) (hd : Small m d) :
    Small (k+m) (a*d) := by
  obtain ⟨ha,z,hz⟩ := ha
  obtain ⟨hd,w,hw⟩ := hd
  refine ⟨?_,z*w,?_⟩
  · rw [abs_mul,pow_add]
    exact mul_le_mul ha hd (abs_nonneg _) (by positivity)
  · rw [pow_add,mul_mul_mul_comm,hz,hw,Int.cast_mul]

lemma pureScale [Fintype S] [Nonempty S] (k m : ℕ) (d : ℚ) (L : Layout S X) (t : X → ℚ)
    (hd : Small m d) (ht : Pure k L t) : Pure (k+m) L (d • t) := by
  classical
  obtain ⟨f,hf,hs,e⟩ := ht
  let i : S := Classical.arbitrary S
  let c (s : S) := if i = s then d else 1
  have cp : ∏ s, c s = d := by simp [c]
  refine ⟨fun s x => f s x * c s,fun s x y h => congrArg (· * c s) (hf s x y h),?_,?_⟩
  · intro s x
    apply smallMul (hs s x)
    unfold c
    split
    · exact hd
    · refine ⟨by simpa using (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n := m)),(2:ℤ)^m,?_⟩
      push_cast
      simp
  · intro x
    simp only [Pi.smul_apply,smul_eq_mul,e,finprod_eq_prod_of_fintype,Finset.prod_mul_distrib,cp]
    exact mul_comm ..

lemma mixScale [Fintype S] [Nonempty S] (k m r : ℕ) (d : ℚ) (L : Layout S X) (t : X → ℚ)
    (hd : Small m d) (h : Mixture k r L t) : Mixture (k+m) r L (d • t) := by
  obtain ⟨I,_,z,n,hz,e⟩ := h
  refine ⟨I,inferInstance,fun i => d • z i,n,fun i => pureScale _ _ _ _ _ hd (hz i),?_⟩
  intro x
  simp only [Pi.smul_apply,smul_eq_mul,e,Finset.mul_sum]

lemma leftScale [Fintype S] [Nonempty S] [Finite Y] (b k m r : ℕ) (d : ℚ)
    (L : Layout S X) (t : X → ℚ) (N : Layout S Y) (u : Y → ℚ)
    (hd : Small m d) (h : Approx (b+m) k r L t N u) :
    Approx b (k+m) r L (d • t) N u := by
  let _ := Fintype.ofFinite Y
  obtain ⟨f,hf,e⟩ := h
  refine ⟨_,mixScale _ _ _ _ _ _ hd hf, fun x => ?_⟩
  have a := ShaAvStarErrorSum.2.2.1 d _ hd.1 hd.2 (e x) (b' := b)
  simpa only [applyK,Pi.smul_apply,smul_eq_mul,finsum_eq_sum_of_fintype,
    mul_sub,Finset.mul_sum,mul_assoc] using a

lemma rightScale [Fintype S] [Nonempty S] [Finite Y] (b k m r : ℕ) (d : ℚ)
    (L : Layout S X) (t : X → ℚ) (N : Layout S Y) (u : Y → ℚ)
    (hd : Small m d) (h : Approx b k r L t N (d • u)) :
    Approx b (k+m) r L t N u := by
  let _ := Fintype.ofFinite Y
  obtain ⟨f,hf,e⟩ := h
  refine ⟨_,mixScale _ _ _ _ _ _ hd hf,fun x => ?_⟩
  simpa only [applyK,Pi.smul_apply,smul_eq_mul,finsum_eq_sum_of_fintype,
    mul_assoc,mul_left_comm,mul_comm] using e x

lemma scalePow {m : ℕ} {d : ℚ} (hd : Small m d) (n : ℕ) : Small (m*n) (d^n) := by
  induction n with
  | zero => exact ⟨by simp,1,by simp⟩
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ]
    exact smallMul ih hd

lemma tpowScale (t : X → ℚ) (d : ℚ) (n : ℕ) :
    tpow (d • t) n = d^n • tpow t n := by
  funext x
  simp [Finset.prod_mul_distrib]

variable [Finite S] [Nonempty S] [Finite Y]

/-- Rescaling a target by a fixed dyadic costs a constant change of rate. -/
lemma compLeft {m : ℕ} {d : ℚ} (hd : Small m d) {L : Layout S X} {t : X → ℚ}
    {N : Layout S Y} {u : Y → ℚ} (h : Comparison L t N u) : Comparison L (d • t) N u := by
  let _ := Fintype.ofFinite S
  intro c hc
  obtain ⟨k,hk⟩ := h (c+m) (by omega)
  refine ⟨k+m,?_⟩
  filter_upwards [hk] with n hn
  rw [Nat.add_mul] at hn
  rw [Nat.add_mul,tpowScale]
  obtain ⟨f,⟨I,inst,z,hi,hz,e⟩,ht⟩ := leftScale _ _ _ _ _ _ _ _ _ (scalePow hd n) hn
  refine ⟨f,⟨I,inst,z,hi.trans ?_,hz,e⟩,ht⟩
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_div_left (by omega) hc)

/-- A common dyadic factor of the input can be moved into each kernel. -/
lemma compRight {m : ℕ} {d : ℚ} (hd : Small m d) {L : Layout S X} {t : X → ℚ}
    {N : Layout S Y} {u : Y → ℚ} (h : Comparison L t N (d • u)) : Comparison L t N u := by
  let _ := Fintype.ofFinite S
  intro c hc
  obtain ⟨k,hk⟩ := h c hc
  refine ⟨k+m,?_⟩
  filter_upwards [hk] with n hn
  rw [tpowScale] at hn
  rw [Nat.add_mul]
  exact rightScale _ _ _ _ _ _ _ _ _ (scalePow hd n) hn

lemma double : Small 1 2 := ⟨by norm_num,4,by norm_num⟩
lemma half : Small 1 (2:ℚ)⁻¹ := ⟨by norm_num,1,by norm_num⟩

end DyadicAction
open DyadicAction

theorem Conjectures.Bsd.ShaAvStarApproxScale : (((∀ {S X : Type} [Fintype S] [Nonempty S] (k m : ℕ) (d : ℚ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small m d → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure k L t → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure (k + m) L (d • t)) ∧ (∀ {S X : Type} [Fintype S] [Nonempty S] (k m r : ℕ) (d : ℚ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small m d → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k r L t → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture (k + m) r L (d • t)) ∧ (∀ {S X Y : Type} [Fintype S] [Nonempty S] [Finite Y] (b k m r : ℕ) (d : ℚ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small m d → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx (b + m) k r L t N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b (k + m) r L (d • t) N u) ∧ (∀ {S X Y : Type} [Fintype S] [Nonempty S] [Finite Y] (b k m r : ℕ) (d : ℚ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small m d → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k r L t N (d • u) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b (k + m) r L t N u) ∧ (∀ {S X Y : Type} [Finite S] [Nonempty S] [Finite X] [Finite Y] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t N (2 • u) ↔ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t N u) ∧ (∀ {S X Y : Type} [Finite S] [Nonempty S] [Finite X] [Finite Y] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L (2 • t) N u ↔ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t N u))) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro S X _ _
    exact pureScale
  · intro S X _ _
    exact mixScale
  · intro S X Y _ _ _
    exact leftScale
  · intro S X Y _ _ _
    exact rightScale
  · intro S X Y _ _ _ _ L t N u
    have e : 2 • u = (2:ℚ) • u := by rw [two_smul,two_smul]
    rw [e]
    refine ⟨compRight double,fun h => compRight half ?_⟩
    rw [inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)]
    exact h
  · intro S X Y _ _ _ _ L t N u
    have e : 2 • t = (2:ℚ) • t := by rw [two_smul,two_smul]
    rw [e]
    refine ⟨?_,compLeft double⟩
    intro h
    simpa only [inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)] using compLeft half h
