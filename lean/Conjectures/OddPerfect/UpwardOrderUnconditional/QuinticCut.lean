import Conjectures.OddPerfect.UpwardOrderUnconditional.QuinticLayer

/-! Dual weights for arbitrary subsets of the two sides of a quintic layer.
Inspiration: the subset test in S3FarTraceAndGaleRyser and the separation
certificate in ElevenCycleFarkasCertificate. No upstream lemma is imported. -/
namespace UpwardOrder.Quintic.Layer
open Finset
open scoped Classical
noncomputable section

variable (L : Layer)

def price (z : ℕ) := 3 + 2 * mark L.J z
def toD (x z : ℕ) := L.price z * L.m x z
def toA (z x : ℕ) := 4 * L.m z x
def outsideGJ := L.D \ (L.G ∪ L.J)
def hitsJ (x : ℕ) := ∑ z ∈ L.J, L.m x z

/-- After the old H term, count each J hit in full for rows of length ≥ 3,
and charge the second J hit on length-two rows. -/
def extra (x : ℕ) := L.aout x + L.hitsJ x - 3
def costA (x : ℕ) := 4 * L.ext x + (L.aout x - 2) + 2 * L.extra x
def giveA (x : ℕ) := 2 * mark L.pairs x + 5 * mark L.singles x + 8 * mark L.sa x
def costD (z : ℕ) := L.price z * L.ext z + 8 * mark L.outsideGJ z
def giveD (z : ℕ) := 20 * mark L.sd z

def block (f : ℕ → ℕ → ℕ) (S T : Finset ℕ) := ∑ i ∈ S, ∑ j ∈ T, f i j
def enter (S T : Finset ℕ) :=
  block L.toA (L.D \ T) S + block L.toD (L.A \ S) T
def leave (S T : Finset ℕ) :=
  block L.toA T (L.A \ S) + block L.toD S (L.D \ T)

variable {L} {err : ℕ}

theorem price_sum (h : L.Valid err) (x : ℕ) :
    (∑ z ∈ L.D, L.toD x z) = 3 * L.aout x + 2 * L.hitsJ x := by
  have he : (L.D.filter (fun z => z ∈ L.J)) = L.J :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr h.Jsub)
  simp only [toD,price,mark,add_mul,mul_assoc,ite_mul,one_mul,zero_mul,
    sum_add_distrib,← mul_sum,← sum_filter,he,aout,hitsJ]

theorem price_A (h : L.Valid err) {x : ℕ} (hx : x ∈ L.A) :
    L.costA x + (∑ z ∈ L.D, L.toA z x) ≤
      L.giveA x + ∑ z ∈ L.D, L.toD x z := by
  rw [price_sum h]
  simp only [costA,extra,giveA,toA,← mul_sum]
  have hc := h.acap x hx
  by_cases hs : x ∈ L.sa
  · rw [show mark L.sa x = 1 by simp [mark,hs]]
    omega
  have ht := h.apos x hx hs
  by_cases h₁ : L.aout x = 1
  · have hm : x ∈ L.singles := mem_filter.mpr ⟨hx,hs,h₁⟩
    rw [show mark L.singles x = 1 by simp [mark,hm]]
    omega
  by_cases h₂ : L.aout x = 2
  · by_cases hm : x ∈ L.pairs
    · rw [show mark L.pairs x = 1 by simp [mark,hm]]
      omega
    have hu : 1 ≤ L.hitsJ x := to_J h hx hs h₂ hm
    omega
  omega

theorem price_D (h : L.Valid err) {z : ℕ} (hz : z ∈ L.D) :
    L.costD z + (∑ x ∈ L.A, L.toD x z) ≤
      L.giveD z + ∑ x ∈ L.A, L.toA z x := by
  simp only [costD,giveD,toD,toA,← mul_sum]
  have hc := Nat.mul_le_mul_left (L.price z) (h.dcap z hz)
  rw [mul_add] at hc
  have hh : L.price z * 4 + 8 * mark L.outsideGJ z ≤
      20 * mark L.sd z + 4 * L.dout z := by
    have hd : z ∉ L.sd → 3 ≤ L.dout z ∧ (z ∉ L.G → 5 ≤ L.dout z) :=
      h.dlow z hz
    by_cases hg : z ∈ L.G
    · have hj := disjoint_left.mp h.disjoint hg
      simp [price,mark,outsideGJ,hg,hj]
      split <;> grind
    by_cases hj : z ∈ L.J <;> simp [price,mark,outsideGJ,hg,hj,hz] <;> split <;> grind
  unfold dout at hh
  omega

theorem cross_split {S T U V : Finset ℕ} (f : ℕ → ℕ → ℕ) (hs : S ⊆ U) (ht : T ⊆ V) :
    (∑ j ∈ T, ∑ i ∈ U, f i j) = block f (U \ S) T + block f S T ∧
    block f S V = block f S (V \ T) + block f S T := by
  unfold block
  constructor
  · rw [sum_comm, sum_sdiff hs]
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => (sum_sdiff ht).symm

/-- Contributions within the cut cancel exactly. Both crossing directions
are retained, including repeated prime factors. -/
theorem weighted_cut (h : L.Valid err) {S T : Finset ℕ} (hs : S ⊆ L.A) (ht : T ⊆ L.D) :
    (∑ x ∈ S, L.costA x) + (∑ z ∈ T, L.costD z) + L.enter S T ≤
      (∑ x ∈ S, L.giveA x) + (∑ z ∈ T, L.giveD z) + L.leave S T := by
  have ha := sum_le_sum fun x hx => price_A h (hs (x := x) hx)
  have hd := sum_le_sum fun z hz => price_D h (ht (x := z) hz)
  obtain ⟨a₁,a₂⟩ := cross_split L.toA ht hs
  obtain ⟨d₁,d₂⟩ := cross_split L.toD hs ht
  rw [sum_add_distrib,sum_add_distrib,a₁] at ha
  rw [sum_add_distrib,sum_add_distrib,d₁] at hd
  unfold enter leave
  unfold block at *
  omega

#print axioms price_A
#print axioms price_D
#print axioms weighted_cut
end
end UpwardOrder.Quintic.Layer
