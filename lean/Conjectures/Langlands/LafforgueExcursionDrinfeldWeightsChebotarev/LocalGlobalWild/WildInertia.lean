
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.WeilPlaceConjugacy
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Wild inertia in characteristic two

An inertia element with all odd roots in inertia has 2-power order on
every finite orbit. On leading terms the action is trivial, since the residue
field has no nontrivial roots of unity of 2-power order.
-/



noncomputable section
namespace LFInfra.LocalGlobalWild.AbsoluteInertia

open FunctionFieldWeilProjection IsLocalRing
variable {F : Type} [Field F] (A : ValuationSubring (SeparableClosure F))

set_option maxHeartbeats 1000000 in
/-- The absolute inertia group is compact in the Krull topology. -/
theorem compact_inertia : IsCompact (inertia A : Set (Absolute F)) := by
  let : TopologicalSpace (SeparableClosure F) := ⊥
  have : DiscreteTopology (SeparableClosure F) := ⟨rfl⟩
  have : ContinuousSMul (Absolute F) (SeparableClosure F) :=
    continuousSMul_iff_stabilizer_isOpen.mpr (fun x => stabilizer_isOpen_of_isIntegral x)
  let S (x : A) : Set (SeparableClosure F) :=
    {z | ∃ y : A, y.val = z ∧ residue A y = residue A x}
  have he : (inertia A : Set (Absolute F)) = (A.decompositionSubgroup F : Set (Absolute F)) ∩
      ⋂ x : A, {g : Absolute F | g • x.val ∈ S x} := by
    ext g
    rw [Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s.property, fun x => ⟨s • x, rfl, ?_⟩⟩
      rw [ResidueField.residue_smul]
      exact DFunLike.congr_fun (MonoidHom.mem_ker.mp hs) _
    · rintro ⟨hg, h⟩
      let s : A.decompositionSubgroup F := ⟨g,hg⟩
      refine ⟨s, MonoidHom.mem_ker.mpr ?_, rfl⟩
      apply RingEquiv.ext
      intro z
      obtain ⟨x, rfl⟩ := residue_surjective z
      obtain ⟨y, hy, e⟩ := h x
      change s • residue A x = residue A x
      rw [← ResidueField.residue_smul, show s • x = y from Subtype.ext hy.symm, e]
  rw [he]
  refine ((WeilPlaceConjugacy.decomposition_closed A).inter (isClosed_iInter ?_)).isCompact
  intro x
  exact (isClosed_discrete (S x)).preimage
    (continuous_id.smul (continuous_const (y := x.val)))

set_option maxHeartbeats 1000000 in
/-- Intersect the compact images of the odd power maps. No continuity of
a subsequent finite quotient is needed. -/
theorem odd_roots (S : Set (Absolute F)) (closed : IsClosed S) (i : Absolute F)
    (hi : i ∈ inertia A) (hs : ∀ n : ℕ, Odd n → i ^ n ∈ S) :
    ∃ g ∈ inertia A, g ∈ S ∧ ∀ n : ℕ, Odd n → ∃ h ∈ inertia A, h ^ n = g := by
  let J := {n : ℕ // Odd n}
  have : Nonempty J := ⟨⟨1, odd_one⟩⟩
  let T (n : J) := S ∩ (fun g : Absolute F => g ^ n.val) '' (inertia A : Set (Absolute F))
  have compact (n : J) : IsCompact (T n) :=
    ((compact_inertia A).image (continuous_id.pow n.val)).inter_left closed
  have sub (n m : J) (dvd : n.val ∣ m.val) : T m ⊆ T n := by
    obtain ⟨d, hd⟩ := dvd
    rintro _ ⟨h, x, hx, rfl⟩
    exact ⟨h, x ^ d, (inertia A).pow_mem hx d, by
      change (x ^ d) ^ n.val = x ^ m.val
      rw [hd, Nat.mul_comm, pow_mul]⟩
  have dir : Directed (· ⊇ ·) T := fun n m =>
    ⟨⟨n.val * m.val, n.property.mul m.property⟩,
      sub n _ (dvd_mul_right _ _), sub m _ (dvd_mul_left _ _)⟩
  have ne (n : J) : (T n).Nonempty := ⟨_, hs n.val n.property, i, hi, rfl⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T dir ne compact (fun n => (compact n).isClosed)
  have h := Set.mem_iInter.mp hg
  obtain ⟨hS, x, hx, ex⟩ := h ⟨1, odd_one⟩
  change x ^ 1 = g at ex
  rw [pow_one] at ex
  exact ⟨g, ex ▸ hx, hS, fun n hn => (h ⟨n,hn⟩).2⟩

set_option maxHeartbeats 1000000 in
/-- Intrinsic ramification criterion, on all nonzero elements of the separable closure. -/
def IsWild (g : Absolute F) : Prop :=
  g ∈ inertia A ∧ ∀ x : SeparableClosure F, x ≠ 0 →
    ∃ y : A, y.val = g x / x ∧ residue A y = 1

variable (g : Absolute F) (roots : ∀ n : ℕ, Odd n → ∃ h ∈ inertia A, h ^ n = g)

include roots in
set_option maxHeartbeats 1000000 in
theorem two_power_on_orbit (x : SeparableClosure F) :
    ∃ k : ℕ, (g ^ (2 ^ k : ℕ)) x = x := by
  classical
  let O := MulAction.orbit (Absolute F) x
  let : TopologicalSpace (SeparableClosure F) := ⊥
  have : DiscreteTopology (SeparableClosure F) := ⟨rfl⟩
  have : ContinuousSMul (Absolute F) (SeparableClosure F) :=
    continuousSMul_iff_stabilizer_isOpen.mpr (fun z => stabilizer_isOpen_of_isIntegral z)
  have fin : O.Finite := (isCompact_range
    (show Continuous (fun s : Absolute F => s • x) from
      continuous_id.smul continuous_const)).finite_of_discrete
  let : Fintype O := fin.fintype
  let q : Absolute F →* Equiv.Perm O := MulAction.toPermHom (Absolute F) O
  obtain ⟨k,m,hm,e⟩ := Nat.exists_eq_two_pow_mul_odd (Fintype.card_pos (α := Equiv.Perm O)).ne'
  obtain ⟨h,_,rfl⟩ := roots m hm
  have eq : q ((h ^ m) ^ (2 ^ k : ℕ)) = 1 := by
    rw [← pow_mul, Nat.mul_comm, ← e, map_pow, pow_card_eq_one]
  let a : O := ⟨x, MulAction.mem_orbit_self x⟩
  exact ⟨k, congrArg (fun f : Equiv.Perm O => (f a).val) eq⟩

set_option maxHeartbeats 1000000 in
theorem wild_of_odd_roots [CharP (SeparableClosure F) 2] (hg : g ∈ inertia A)
    (hr : ∀ n : ℕ, Odd n → ∃ h ∈ inertia A, h ^ n = g) : IsWild A g := by
  refine ⟨hg, fun x hx => ?_⟩
  obtain ⟨k,hk⟩ := two_power_on_orbit A g hr x
  suffices aux : ∀ n : ℕ, ∀ s ∈ inertia A, (s ^ (2 ^ n : ℕ)) x = x →
      ∃ y : A, y.val = s x / x ∧ residue A y = 1 from aux k g hg hk
  intro n
  induction n with
  | zero =>
    intro s _ h
    simp only [pow_zero, pow_one] at h
    exact ⟨1, by rw [h, div_self hx]; rfl, map_one _⟩
  | succ n ih =>
    intro s hs e
    rw [pow_succ', pow_mul] at e
    obtain ⟨y, hy, ey⟩ := ih _ ((inertia A).pow_mem hs 2) e
    obtain ⟨u, hu, rfl⟩ := hs
    let s := u.val
    let r := s x / x
    have nr : r ≠ 0 := div_ne_zero ((map_ne_zero s).mpr hx) hx
    have prod : s r * r = y.val := by
      rw [hy, sq]
      change s (s x / x) * (s x / x) = s (s x) / x
      rw [map_div₀, div_mul_div_cancel₀ ((map_ne_zero s).mpr hx)]
    have mem : r ∈ A := by
      rcases A.mem_or_inv_mem r with h|h
      · exact h
      have hi : s r⁻¹ ∈ A := (u • (⟨r⁻¹,h⟩ : A)).property
      have eq : s r⁻¹ * y.val = r := by
        rw [map_inv₀, ← prod, inv_mul_cancel_left₀ ((map_ne_zero s).mpr nr)]
      exact eq ▸ A.toSubring.mul_mem hi y.property
    let z : A := ⟨r,mem⟩
    refine ⟨z,rfl,?_⟩
    have hres : residue A (u • z) = residue A z := by
      rw [ResidueField.residue_smul]
      exact DFunLike.congr_fun (MonoidHom.mem_ker.mp hu) _
    have hr2 : residue A z ^ 2 = 1 := by
      rw [sq]
      exact (congrArg (fun t => t * residue A z) hres.symm).trans
        (by rw [← map_mul, show (u • z) * z = y from Subtype.ext prod, ey])
    have ch : (2 : ResidueField A) = 0 := by
      have chA : (2 : A) = 0 := Subtype.ext (by
        change (2 : SeparableClosure F) = 0
        exact_mod_cast CharP.cast_eq_zero (SeparableClosure F) 2)
      simpa only [map_ofNat, map_zero] using congrArg (residue A) chA
    have eq : (residue A z - 1) ^ 2 = 0 := by
      rw [sub_sq, hr2, ch, zero_mul, zero_mul, sub_zero, one_pow, one_add_one_eq_two, ch]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero eq)

end LFInfra.LocalGlobalWild.AbsoluteInertia
end
