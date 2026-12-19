import Mathlib

/-! The finite layer reduction in QUINTIC2.md. All assumptions about a layer
are explicit. The elementary counting proof does not use p-adic results. -/
namespace UpwardOrder.Quintic
open Finset
open scoped Classical
noncomputable section

theorem pair_mod {p y u v h : ℕ} (hp : p % 5 = 1) (hy : y % 5 = 1)
    (hu : u % 5 ≠ 1) (hv : v % 5 ≠ 1)
    (he : y^2+y+1 = p^h*u*v) :
    (u % 5 = 2 ∧ v % 5 = 4) ∨ (u % 5 = 4 ∧ v % 5 = 2) := by
  have hs := congrArg (fun x : ℕ => x % 5) he
  have h : 3 = (u % 5 * (v % 5)) % 5 := by
    rw [Nat.add_mod, Nat.add_mod (y^2) y, Nat.pow_mod, hy, Nat.mul_mod _ v, Nat.mul_mod _ u,
        Nat.pow_mod p h, hp] at hs
    simpa only [one_pow, Nat.mod_eq_of_lt (by decide : 1 < 5), one_mul, Nat.mod_mod] using hs
  have hu' := Nat.mod_lt u (by decide : 0 < 5)
  have hv' := Nat.mod_lt v (by decide : 0 < 5)
  generalize u % 5 = a, v % 5 = b at *
  interval_cases a <;> interval_cases b <;> norm_num at *

#print axioms pair_mod

structure Layer where
  A : Finset ℕ
  D : Finset ℕ
  G : Finset ℕ
  J : Finset ℕ
  sa : Finset ℕ
  sd : Finset ℕ
  m : ℕ → ℕ → ℕ
  ext : ℕ → ℕ
  p : ℕ

namespace Layer
variable (L : Layer)

def aout (x : ℕ) := ∑ z ∈ L.D, L.m x z
def dout (z : ℕ) := ∑ x ∈ L.A, L.m z x
def ia := ∑ x ∈ L.A, L.ext x
def idIn := ∑ z ∈ L.D, L.ext z
def incoming := L.ia + L.idIn
def H := ∑ x ∈ L.A, (L.aout x - 2)
def singles := L.A.filter fun x => x ∉ L.sa ∧ L.aout x = 1
def pairs := L.A.filter fun x => x ∉ L.sa ∧ L.aout x = 2 ∧
  ∀ z ∈ L.D, 0 < L.m x z → z ∈ L.G

/-- Per-column capacity, row types and arithmetic data. The last field
gives the bounded exceptional set in the single-output injection. -/
structure Valid (err : ℕ) : Prop where
  Gsub : L.G ⊆ L.D
  Jsub : L.J ⊆ L.D
  disjoint : Disjoint L.G L.J
  pmod : L.p % 5 = 1
  amod : ∀ x ∈ L.A, x % 5 = 1
  dmod : ∀ z ∈ L.D, z % 5 ≠ 1
  other : ∀ z ∈ L.D, z ∉ L.G → z % 5 ≠ 3 → z ∈ L.J
  acap : ∀ x ∈ L.A, L.ext x + (∑ z ∈ L.D, L.m z x) ≤ 2
  dcap : ∀ z ∈ L.D, L.ext z + (∑ x ∈ L.A, L.m x z) ≤ 4
  factors : ∀ x ∈ L.A, x ∉ L.sa → ∃ h : ℕ, L.p^h ≤ x^2 ∧
    x^2+x+1 = L.p^h * ∏ z ∈ L.D, z^(L.m x z)
  dlow : ∀ z ∈ L.D, z ∉ L.sd → 3 ≤ L.dout z ∧ (z ∉ L.G → 5 ≤ L.dout z)
  single_inj : ∃ S : Finset ℕ, S ⊆ L.singles ∧ L.singles.card ≤ S.card + err ∧
    ∃ z : ℕ → ℕ, Set.InjOn z S ∧ ∀ y ∈ S, z y ∈ L.D ∧ z y ∉ L.G ∧ z y ∉ L.J


variable {L} {err : ℕ}

theorem Valid.apos (h : L.Valid err) (x : ℕ) (hx : x ∈ L.A) (hn : x ∉ L.sa) :
    1 ≤ L.aout x := by
  obtain ⟨k,hk,he⟩ := h.factors x hx hn
  by_contra! hf
  have hz : ∀ z ∈ L.D, L.m x z = 0 := by
    intro z hz
    have hh : L.m x z ≤ L.aout x :=
      single_le_sum (f := L.m x) (fun _ _ => Nat.zero_le _) hz
    omega
  rw [prod_eq_one (fun z hz' => by rw [hz z hz',pow_zero]), mul_one] at he
  omega

theorem get_pos {D : Finset ℕ} {m : ℕ → ℕ} (h : 0 < ∑ z ∈ D, m z) :
    ∃ z ∈ D, 0 < m z := by
  by_contra! hn
  rw [sum_eq_zero (fun z hz => Nat.eq_zero_of_le_zero (hn z hz))] at h
  omega

theorem Valid.two (h : L.Valid err) (x : ℕ) (hx : x ∈ L.A) (hn : x ∉ L.sa)
    (ht : L.aout x = 2) :
    ∃ u ∈ L.D, ∃ v ∈ L.D, ∃ k : ℕ, x^2+x+1 = L.p^k*u*v ∧
      0 < L.m x u ∧ 0 < L.m x v ∧ ∀ z ∈ L.D, 0 < L.m x z → z = u ∨ z = v := by
  obtain ⟨k,_,he⟩ := h.factors x hx hn
  unfold aout at ht
  obtain ⟨u,hu,hm⟩ := get_pos (D := L.D) (m := L.m x) (by omega)
  let r := fun z => L.m x z - (if z = u then 1 else 0)
  have hr : ∀ z, L.m x z = (if z = u then 1 else 0) + r z := by
    intro z
    unfold r
    split
    · subst z; omega
    · omega
  have hr1 : ∑ z ∈ L.D, r z = 1 := by
    have heq := sum_congr (s₁ := L.D) rfl (fun z _ => hr z)
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left hu] at heq
    have eq2 := ht.symm.trans heq
    omega
  obtain ⟨v,hv,hv'⟩ := get_pos (D := L.D) (m := r) (by omega)
  have hrest : ∑ z ∈ L.D.erase v, r z = 0 := by
    rw [← add_sum_erase _ _ hv] at hr1
    omega
  have hr' : ∀ z ∈ L.D, r z = if z = v then 1 else 0 := by
    intro z hz
    split
    · subst z; rw [← add_sum_erase _ _ hv] at hr1; omega
    next hh =>
      have hb := single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨hh,hz⟩)
      omega
  refine ⟨u,hu,v,hv,k,?_,hm,by have := hr v; omega,?_⟩
  · have ht' : (∏ z ∈ L.D, z^(L.m x z)) =
        ∏ z ∈ L.D, ((if z = u then z else 1) * (if z = v then z else 1)) := by
      refine prod_congr rfl fun z hz => ?_
      rw [hr z,hr' z hz,pow_add]
      split_ifs <;> simp
    rw [he,ht',prod_mul_distrib,prod_ite_eq',prod_ite_eq',ite_eq_left hu,
      ite_eq_left hv,mul_assoc]
  · intro z hz hp
    have hz' := hr z
    rw [hr' z hz] at hz'
    by_contra! hf
    rw [ite_eq_right hf.1,ite_eq_right hf.2] at hz'
    omega

#print axioms Valid.apos
#print axioms Valid.two

def mark (S : Finset ℕ) (x : ℕ) : ℕ := if x ∈ S then 1 else 0

theorem mark_le (S T : Finset ℕ) : (∑ x ∈ T, mark S x) ≤ S.card := by
  unfold mark
  rw [← sum_filter]
  simp only [sum_const, smul_eq_mul, mul_one]
  exact card_le_card fun x hx => (mem_filter.mp hx).2

theorem single_card (h : L.Valid err) :
    L.G.card + L.J.card + L.singles.card ≤ L.D.card + err := by
  obtain ⟨S, _, he, z, hi, hz⟩ := h.single_inj
  have hh : Disjoint (L.G ∪ L.J) (S.image z) := by
    rw [Finset.disjoint_left]
    intro _ hw hw'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw'
    exact (mem_union.mp hw).elim (hz y hy).2.1 (hz y hy).2.2
  have hs : L.G ∪ L.J ∪ S.image z ⊆ L.D := by
    refine union_subset (union_subset h.Gsub h.Jsub) ?_
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    exact (hz y hy).1
  have hc := card_le_card hs
  rw [card_union_of_disjoint hh, card_union_of_disjoint h.disjoint, card_image_of_injOn hi] at hc
  omega

theorem two_support (h : L.Valid err) {x : ℕ} (hx : x ∈ L.A)
    (hn : x ∉ L.sa) (ht : L.aout x = 2) :
    ∃ u ∈ L.D, ∃ v ∈ L.D, ∃ k : ℕ, x^2+x+1 = L.p^k*u*v ∧
      u % 5 = 2 ∧ v % 5 = 4 ∧ 0 < L.m x u ∧ 0 < L.m x v ∧
      ∀ z ∈ L.D, 0 < L.m x z → z = u ∨ z = v := by
  obtain ⟨u,hu,v,hv,k,he,hm,hv',hz⟩ := h.two x hx hn ht
  rcases pair_mod h.pmod (h.amod x hx) (h.dmod u hu) (h.dmod v hv) he with t|t
  · exact ⟨u,hu,v,hv,k,he,t.1,t.2,hm,hv',hz⟩
  · exact ⟨v,hv,u,hu,k,by rw [he,mul_right_comm],t.2,t.1,hv',hm,
      fun z hD ht' => (hz z hD ht').symm⟩

theorem to_J (h : L.Valid err) {x : ℕ} (hx : x ∈ L.A)
    (hn : x ∉ L.sa) (ht : L.aout x = 2) (hb : x ∉ L.pairs) :
    1 ≤ ∑ z ∈ L.J, L.m x z := by
  obtain ⟨u,hu,v,hv,k,_,hu',hv',_,_,hz⟩ := two_support h hx hn ht
  unfold pairs at hb
  rw [mem_filter] at hb
  have hnot : ¬ ∀ z ∈ L.D, 0 < L.m x z → z ∈ L.G :=
    fun hf => hb ⟨hx,hn,ht,hf⟩
  push Not at hnot
  obtain ⟨z,hD,hm,hn'⟩ := hnot
  have hJ := h.other z hD hn' (by rcases hz z hD hm with rfl|rfl <;> omega)
  exact hm.trans_le (single_le_sum (f := L.m x) (fun _ _ => Nat.zero_le _) hJ)


theorem from_D (h : L.Valid err) :
    L.ia + 5*L.D.card ≤ 2*L.A.card + 5*L.sd.card + 2*L.G.card := by
  have hc := sum_le_sum h.acap
  rw [sum_add_distrib, sum_comm (s := L.A) (t := L.D)] at hc
  have hb : ∑ _z ∈ L.D, 5 ≤
      ∑ z ∈ L.D, (L.dout z + 5*mark L.sd z + 2*mark L.G z) := by
    refine sum_le_sum fun z hz => ?_
    by_cases hs : z ∈ L.sd
    · simp [mark,hs]; omega
    obtain ⟨h1,h2⟩ := h.dlow z hz hs
    by_cases hg : z ∈ L.G
    · simp only [mark, ite_eq_left hg, ite_eq_right hs]; omega
    · specialize h2 hg
      omega
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hb
  simp only [sum_const, smul_eq_mul] at hc hb
  have := mark_le L.sd L.D
  have := mark_le L.G L.D
  unfold ia
  unfold dout at hb
  omega

theorem from_A (h : L.Valid err) :
    L.idIn + 2*L.A.card + L.H ≤ 4*L.D.card + L.singles.card + 2*L.sa.card := by
  have hc := sum_le_sum h.dcap
  rw [sum_add_distrib, sum_comm (s := L.D) (t := L.A)] at hc
  have hb : ∑ x ∈ L.A, (2 + (L.aout x - 2)) ≤
      ∑ x ∈ L.A, (L.aout x + mark L.singles x + 2*mark L.sa x) := by
    refine sum_le_sum fun x hx => ?_
    by_cases hs : x ∈ L.sa
    · simp only [mark, ite_eq_left hs]; omega
    have := h.apos x hx hs
    by_cases ht : L.aout x = 1
    · have hm : x ∈ L.singles := mem_filter.mpr ⟨hx,hs,ht⟩
      simp only [mark, ite_eq_left hm]; omega
    omega
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at hc hb
  rw [← mul_sum] at hb
  have := mark_le L.sa L.A
  have := mark_le L.singles L.A
  unfold idIn H aout
  unfold aout at hb
  omega

theorem charge (h : L.Valid err) :
    L.A.card ≤ 4*L.J.card + L.pairs.card + L.singles.card + L.sa.card + L.H := by
  have hc : ∑ z ∈ L.J, ∑ x ∈ L.A, L.m x z ≤ ∑ _z ∈ L.J, 4 := by
    exact sum_le_sum fun z hz => (Nat.le_add_left _ _).trans (h.dcap z (h.Jsub hz))
  rw [sum_comm] at hc
  have hb : ∑ _x ∈ L.A, 1 ≤ ∑ x ∈ L.A,
      ((∑ z ∈ L.J, L.m x z) + mark L.pairs x + mark L.singles x +
        mark L.sa x + (L.aout x - 2)) := by
    refine sum_le_sum fun x hx => ?_
    by_cases hs : x ∈ L.sa
    · simp only [mark, ite_eq_left hs]; omega
    have := h.apos x hx hs
    by_cases ht : L.aout x = 1
    · have hm : x ∈ L.singles := mem_filter.mpr ⟨hx,hs,ht⟩
      simp only [mark, ite_eq_left hm]; omega
    by_cases ht' : L.aout x = 2
    · by_cases hp : x ∈ L.pairs
      · simp only [mark, ite_eq_left hp]; omega
      have := to_J h hx hs ht' hp
      omega
    omega
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hc hb
  have := mark_le L.sa L.A
  have := mark_le L.singles L.A
  have := mark_le L.pairs L.A
  unfold H
  omega

/-- QUINTIC2 (3), keeping the cost of the single-output exceptions. -/
theorem layer_bound (h : L.Valid err) :
    3*L.incoming + L.ia + L.H + 3*L.singles.card ≤
      2*L.pairs.card + 8*L.sa.card + 20*L.sd.card + 8*err := by
  have := single_card h
  have := from_D h
  have := from_A h
  have := charge h
  unfold incoming
  omega

#print axioms single_card
#print axioms two_support
#print axioms to_J
#print axioms from_A
#print axioms from_D
#print axioms charge
#print axioms layer_bound

end Layer
end
end UpwardOrder.Quintic
