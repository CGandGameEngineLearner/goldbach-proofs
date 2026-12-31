
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.WeylWords


/-! Parabolic factorization on full root data. Minimality is with respect to
the ambient simple length. No Coxeter presentation is required as input. -/
noncomputable section
namespace LFInfra.RootTits.FiniteRootDatum
open RootPairing
variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (R : FiniteRootDatum ι X Y) (b : R.datum.Base)

/-- Minimal representatives for the cosets u W_I. -/
def representatives (I : Set ι) : Set (R.datum.weylGroup) :=
  {u | ∀ v ∈ R.parabolic I, R.length b u ≤ R.length b (u * v)}

variable {I : Set ι} {u v w : R.datum.weylGroup} {l : List ι}

/-- Shortest in the subalphabet, before comparison to ambient length. -/
def Short (I : Set ι) (l : List ι) : Prop :=
  Over I l ∧ ∀ m, Over I m → R.word m = R.word l → l.length ≤ m.length

theorem short_exists (hv : v ∈ R.parabolic I) :
    ∃ l, R.Short I l ∧ R.word l = v := by
  classical
  obtain ⟨a, ha, he⟩ := R.mem_parabolic_iff.mp hv
  have hex : ∃ n, ∃ m : List ι, Over I m ∧ R.word m = v ∧ m.length = n :=
    ⟨_, a, ha, he, rfl⟩
  obtain ⟨m, hm, hmv, hlen⟩ := Nat.find_spec hex
  refine ⟨m, ⟨hm, fun k hk hk' => ?_⟩, hmv⟩
  rw [hlen]
  exact Nat.find_min' hex ⟨_, hk, hk'.trans hmv, rfl⟩

theorem short_init {i : ι} (hl : R.Short I (l ++ [i])) : R.Short I l ∧ i ∈ I := by
  obtain ⟨h, hi⟩ := over_append.mp hl.1
  refine ⟨⟨h, fun m hm he => ?_⟩, hi i (by simp)⟩
  have hh := hl.2 _ (over_append.mpr ⟨hm, hi⟩) (by rw [word_append, he, word_append])
  simpa using hh

theorem short_pos (hI : I ⊆ b.support) {i : ι} (hl : R.Short I (l ++ [i])) :
    b.IsPos (R.act (R.word l) i) := by
  obtain ⟨h, hi⟩ := R.short_init hl
  by_contra hn
  obtain ⟨m, hm, he, he'⟩ := R.exchange b hI h.1 (b.isPos_of_mem_support (hI hi)) hn
  have hh := hl.2 m hm (by rw [word_append, word_singleton, he])
  simp only [List.length_append, List.length_singleton] at hh
  omega

theorem minimal_preserves_pos (hu : u ∈ R.representatives b I) {i : ι}
    (hi : b.IsPos i) (hr : R.refl i ∈ R.parabolic I) : b.IsPos (R.act u i) := by
  by_contra hn
  exact (R.length_drop b hi hn).not_ge (hu _ hr)

/-- A shortest parabolic suffix appended to a minimal representative stays reduced. -/
theorem length_short (hI : I ⊆ b.support) (hu : u ∈ R.representatives b I)
    (hl : R.Short I l) : R.length b (u * R.word l) = R.length b u + l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l i ih =>
    obtain ⟨h, hi⟩ := R.short_init hl
    have hw := R.mem_parabolic_iff.mpr ⟨_, h.1, rfl⟩
    have hr : R.refl (R.act (R.word l) i) ∈ R.parabolic I := by
      rw [← mul_inv_cancel_right (R.refl (R.act (R.word l) i)) (R.word l),
          ← commute_refl]
      exact mul_mem (mul_mem hw (R.refl_mem I hi)) (inv_mem hw)
    have hp := R.minimal_preserves_pos b hu (R.short_pos b hI hl) hr
    rw [word_append, word_singleton, ← mul_assoc, R.length_rise b (w := u * R.word l) (hI hi)
        (by rw [act_mul]; exact hp), ih h, List.length_append, List.length_singleton, add_assoc]

theorem length_add (hI : I ⊆ b.support) (hu : u ∈ R.representatives b I)
    (hv : v ∈ R.parabolic I) : R.length b (u * v) = R.length b u + R.length b v := by
  obtain ⟨a, ha, rfl⟩ := R.short_exists hv
  have h1 : (1 : (R.datum.weylGroup)) ∈ R.representatives b I := fun x _ => by simp
  have h := R.length_short b hI h1 ha
  rw [one_mul, length_one, zero_add] at h
  rw [R.length_short b hI hu ha, h]

/-- Existence by minimization inside a coset. -/
theorem factor (I : Set ι) (w : (R.datum.weylGroup)) :
    ∃ u ∈ R.representatives b I, ∃ v ∈ R.parabolic I, u * v = w := by
  classical
  have h : ∃ n, ∃ t ∈ R.parabolic I, R.length b (w * t) = n :=
    ⟨_, 1, (R.parabolic I).one_mem, rfl⟩
  obtain ⟨t, ht, he⟩ := Nat.find_spec h
  refine ⟨w * t, ?_, t⁻¹, inv_mem ht, mul_inv_cancel_right w t⟩
  intro v hv
  rw [he, mul_assoc]
  exact Nat.find_min' h ⟨t * v, mul_mem ht hv, rfl⟩

theorem unique_minimal (hI : I ⊆ b.support) (hu : u ∈ R.representatives b I)
    (hv : v ∈ R.parabolic I) (huv : u * v ∈ R.representatives b I) : v = 1 := by
  have h := huv v⁻¹ (inv_mem hv)
  rw [mul_inv_cancel_right, R.length_add b hI hu hv] at h
  exact (R.length_zero b).mp (by omega)

/-- Multiplication identifies the product of the set of representatives and
the subgroup with the whole Weyl group. -/
def factorEquiv (hI : I ⊆ b.support) : (R.representatives b I × R.parabolic I) ≃ (R.datum.weylGroup) :=
  Equiv.ofBijective (fun p => p.1.val * p.2.val) <| by
    constructor
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ (he : u * v = x * y)
      have h : u * (v * y⁻¹) = x := by rw [← mul_assoc, he, mul_inv_cancel_right]
      have hvy := R.unique_minimal b hI hu (mul_mem hv (inv_mem hy)) (h.symm ▸ hx)
      rw [hvy, mul_one] at h
      subst x
      obtain rfl := mul_inv_eq_one.mp hvy
      rfl
    · intro w
      obtain ⟨u, hu, v, hv, he⟩ := R.factor b I w
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), he⟩

@[simp] theorem factorEquiv_apply (hI : I ⊆ b.support)
    (p : R.representatives b I × R.parabolic I) :
    R.factorEquiv b hI p = p.1.val * p.2.val := rfl

theorem length_factorEquiv (hI : I ⊆ b.support)
    (p : R.representatives b I × R.parabolic I) :
    R.length b (R.factorEquiv b hI p) = R.length b p.1.val + R.length b p.2.val :=
  R.length_add b hI p.1.property p.2.property

end LFInfra.RootTits.FiniteRootDatum
