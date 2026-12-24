import Conjectures.Bsd.ClosureDotPort02.HwThetaRR
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

-- Adapted from EC/RR 18ed6d14062465fa1675cdfbdd19eec4770c9838 pencil-trick tail and Spectral/Pencil 65a9ce8e30bc2d20efa72f83507e08c043755156.
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC
open Filter Function Module
namespace Theta
variable (T : Theta) {d : ℤ}

variable {T} {e : ℤ} {z w : Z} {s t f : Z → ℂ}

def multiply (hs : T.Sec d z s) {j : ℤ} {u : Z} (hd : d+e = j) (hz : z+w = u) :
    T.space e w →ₗ[ℂ] T.space j u where
  toFun a := ⟨_,(hs.mul (space_sec a)).adjust hd hz⟩
  map_add' _ _ := Subtype.ext <| funext fun x ↦ mul_add (s x) _ _
  map_smul' c _ := Subtype.ext <| funext fun x ↦ mul_left_comm (s x) c _

/-- Base point free pencil trick. -/
lemma pencil_trick (hs : T.Sec d z s) (ht : T.Sec d z t)
    (cover : ∀ x, s x ≠ 0 ∨ t x ≠ 0) (hd : 0 < d)
    (he : d ≤ e) (hne : e = d → pr w ≠ pr z)
    (hf : T.Sec (d+e) (z+w) f) :
    ∃ a b, T.Sec e w a ∧ T.Sec e w b ∧ ∀ x, f x = s x * a x + t x * b x := by
  let row : (T.space e w × T.space e w) →ₗ[ℂ] T.space (d+e) (z+w) :=
    (multiply hs rfl rfl).coprod (multiply ht rfl rfl)
  let col : T.space (e-d) (w-z) →ₗ[ℂ] (T.space e w × T.space e w) :=
    (multiply ht (add_sub_cancel ..) (add_sub_cancel ..)).prod
      (-multiply hs (add_sub_cancel ..) (add_sub_cancel ..))
  have le : LinearMap.ker row ≤ LinearMap.range col := by
    rintro ⟨a,b⟩ hab
    rw [LinearMap.mem_ker] at hab
    have eq (x) : s x * a.val x + t x * b.val x = 0 :=
      congrArg (fun y ↦ y.val x) hab
    let g : Bool → Z → ℂ := fun i ↦ if i then s else t
    let h : Bool → Z → ℂ := fun i ↦ if i then (fun x ↦ -b.val x) else a.val

    have hg : ∀ i, T.Sec d z (g i) := by rintro (_|_); exact ht; exact hs
    have hh : ∀ i, T.Sec (e-d+d) (w-z+z) (h i) := by
      rw [sub_add_cancel,sub_add_cancel]
      rintro (_|_)
      · exact space_sec a
      · exact (space_sec b).neg
    have compat : ∀ i j x, h i x * g j x = h j x * g i x := by
      rintro (_|_) (_|_) x <;> simp [h,g]
      · linear_combination eq x
      · linear_combination -eq x
    obtain ⟨v,hv,ev⟩ := sec_glue hg hh compat fun x ↦
      (cover x).elim (fun hx ↦ ⟨true,hx⟩) (fun hx ↦ ⟨false,hx⟩)
    refine ⟨⟨v,hv⟩, Prod.ext (Subtype.ext (funext fun x ↦ ?_)) (Subtype.ext (funext fun x ↦ ?_))⟩
    · exact (mul_comm (t x) (v x)).trans (ev false x).symm
    · change -(s x * v x) = b.val x
      rw [neg_eq_iff_eq_neg, mul_comm]
      exact (ev true x).symm

  have surj : Surjective row := by
    rw [←LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq (row.range.finrank_le.antisymm ?_)
    have h0 := (Submodule.finrank_mono le).trans col.finrank_range_le
    have h1 := row.finrank_range_add_finrank_ker
    rw [finrank_prod] at h1
    have h2 := T.finrank_space (w-z) (sub_nonneg.mpr he) fun h ↦ by
      rw [map_sub]
      exact sub_ne_zero.mpr (hne (by omega))
    have h3 := T.rr w (hd.trans_le he)
    have h4 := T.rr (z+w) (show 0 < d+e by omega)
    omega
  obtain ⟨⟨a,b⟩,e⟩ := surj ⟨f,hf⟩
  exact ⟨_,_,space_sec a, space_sec b, fun x ↦ congrArg (fun y ↦ y.val x) e.symm⟩

end Theta
end OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.RankCircuits.Spectral

open EC Module

/-- Basepoint-free pair of sections of degree two. -/
structure Pencil (T : Theta) where
  label : Z
  den : Z → ℂ
  num : Z → ℂ
  den_sec : T.Sec 2 label den
  num_sec : T.Sec 2 label num
  cover : ∀ x, den x ≠ 0 ∨ num x ≠ 0

namespace Pencil

variable {T : Theta} (p : Pencil T)

def flip : Pencil T where
  label := -p.label
  den x := p.den (-x)
  num x := p.num (-x)
  den_sec := p.den_sec.flip
  num_sec := p.num_sec.flip
  cover x := p.cover (-x)

/-- Read ratio on a point. Only used where `den` is nonzero. -/
def val (x : Pt) := p.num x.up / p.den x.up

theorem val_pr (x : Z) : p.val (pr x) = p.num x / p.den x := by
  rw [val, p.num_sec.per.congr (pr_up (pr x)), p.den_sec.per.congr (pr_up (pr x))]
  exact mul_div_mul_left _ _ (zpow_ne_zero _ (mult_ne _ _))

theorem span : T.space 2 p.label = Submodule.span ℂ {p.den, p.num} := by
  let V := T.space 2 p.label
  let d : V := ⟨p.den, p.den_sec⟩
  let n : V := ⟨p.num, p.num_sec⟩
  let L : (ℂ × ℂ) →ₗ[ℂ] V :=
    (LinearMap.toSpanSingleton ℂ V d).coprod (LinearMap.toSpanSingleton ℂ V n)
  have dim : finrank ℂ (ℂ × ℂ) = finrank ℂ V := by
    have : (finrank ℂ V : ℤ) = 2 := T.rr _ (by decide)
    simpa using show 2 = finrank ℂ V by omega
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,b⟩ h
    have e x : a * p.den x + b * p.num x = 0 :=
      congrArg (fun v : V => v.val x) h
    apply Prod.ext
    · obtain ⟨x, hx⟩ := p.num_sec.exists_zero (by decide)
      simpa [hx, (p.cover x).resolve_right (not_not.mpr hx)] using e x
    · obtain ⟨x, hx⟩ := p.den_sec.exists_zero (by decide)
      simpa [hx, (p.cover x).resolve_left (not_not.mpr hx)] using e x
  apply le_antisymm
  · intro v hv
    obtain ⟨⟨a,b⟩, e⟩ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj ⟨v, hv⟩
    exact Submodule.mem_span_pair.mpr ⟨a, b, congrArg Subtype.val e⟩
  · exact Submodule.span_le.mpr (Set.pair_subset p.den_sec p.num_sec)

theorem mul_space {d : ℤ} {z : Z} (hd : 2 ≤ d) (hne : d = 2 → pr z ≠ pr p.label) :
    T.space 2 p.label * T.space d z = T.space (2+d) (p.label+z) := by
  apply le_antisymm
  · exact Submodule.mul_le.mpr fun _ ha _ hb => Theta.Sec.mul ha hb
  · intro f hf
    obtain ⟨a,b,ha,hb,e⟩ :=
      Theta.pencil_trick p.den_sec p.num_sec p.cover (by decide) hd hne hf
    rw [show f = p.den * a + p.num * b from funext e]
    exact Submodule.add_mem _ (Submodule.mul_mem_mul p.den_sec ha)
      (Submodule.mul_mem_mul p.num_sec hb)

/-- High power, with one different label. -/
theorem pow_space (q : Pencil T) (hne : pr q.label ≠ pr p.label) (k : ℕ) :
    T.space 2 p.label ^ k * T.space 2 q.label =
      T.space (2*k + 2) (k • p.label + q.label) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, p.mul_space (by omega)]
    · rw [show 2 * (k+1 : ℕ) + 2 = (2 + (2*k + 2) : ℤ) by omega,
        succ_nsmul', add_assoc]
    · intro h
      have : k = 0 := by omega
      subst k; simpa

end Pencil

variable {T : Theta}

theorem space_zero : T.space 0 0 = 1 := by
  apply le_antisymm
  · intro f hf
    exact Submodule.mem_one.mpr ⟨f 0, funext fun x => Theta.Sec.constant hf 0 x⟩
  · intro _ h
    obtain ⟨a, rfl⟩ := Submodule.mem_one.mp h
    exact T.sec_const a

theorem Pencil.pairs (p q : Pencil T) (hne : pr q.label ≠ pr p.label) (k : ℕ) :
    (T.space 2 p.label * T.space 2 q.label) ^ k =
      T.space (4*k) (k • (p.label + q.label)) := by
  induction k with
  | zero => simp [space_zero]
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      rw [Nat.zero_add, pow_one, p.mul_space le_rfl (fun _ => hne),
          Nat.cast_one, one_smul, mul_one]; rfl
    rw [pow_succ', ih, mul_assoc, q.mul_space (by omega) (by omega),
      p.mul_space (by omega) (by omega),
      show 4 * (k+1 : ℕ) = (2 + (2 + 4*k) : ℤ) by omega,
      succ_nsmul', add_assoc]

open Filter

/-- Find a section nonzero on a prescribed finite sample. -/
theorem exists_nonzero (T : Theta) {d : ℤ} (hd : 2 ≤ d) (z : Z)
    {I : Type*} [Finite I] (x : I → Z) :
    ∃ f, T.Sec d z f ∧ ∀ i, f (x i) ≠ 0 := by
  have h₁ : ∀ᶠ a in generic, ∀ i, T.psi a (x i) ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [generic_ne (-pr (x i))] with a ha
    rw [Ne, T.psi_eq_zero, add_comm, eq_neg_iff_add_eq_zero.symm]
    exact ha
  obtain ⟨a,ha⟩ := h₁.exists
  let k := (d-2).toNat
  let y := z - k • a
  have h₂ : ∀ᶠ b in generic, ∀ i, T.psi (y-b) (x i) ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [generic_ne (pr (x i) + pr y)] with b hb
    rw [Ne, T.psi_eq_zero, map_sub, ← add_sub_assoc, sub_eq_zero]
    exact Ne.symm hb
  obtain ⟨b,hb,hc⟩ := (h₁.and h₂).exists
  refine ⟨_, (((T.sec_psi a).pow k).mul ((T.sec_psi b).mul (T.sec_psi (y-b)))).adjust
    (by dsimp [k]; omega) (by dsimp [y]; abel), fun i => ?_⟩
  exact mul_ne_zero (pow_ne_zero _ (ha i)) (mul_ne_zero (hb i) (hc i))

end OAI.NumberTheory.RankCircuits.Spectral
