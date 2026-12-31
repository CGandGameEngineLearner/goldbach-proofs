import Conjectures.TriangleLogSaving.Eg05.Bundle

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
open Fourier

variable {M P W A F D E K L : ℕ} [NeZero L] {T U J : Finset ℕ} {S : Finset Walk}
  {B : Oct Segment} {C G Z c : ℝ}

def anchorTag (p : Walk) (i : Fin 4) := (i,(Seat.atEdge i).tag p)
def tagsApart (S : Finset Walk) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ i : Fin 4, ¬ (Seat.atEdge i).same x y

lemma tag_bound (S : Finset Walk) :
    Pack.energy worth (Pack.meet anchorTag) S ≤
      ∑ i : Fin 4, Pack.energy worth (Seat.atEdge i).same S := by
  apply Pack.energy_le worth S anchorTag worth_nonneg
  rintro x _ y _ ⟨i,j,he⟩
  have hi : i = j := congrArg Prod.fst he
  subst j
  exact ⟨i,congrArg Prod.snd he⟩

lemma Shape.turn (h : Shape B M W A F D E) (o : Seat) :
    ∃ X Y Z T, Shape (o.turn B) M W X Y Z T ∧ volume X Y Z T = volume A F D E := by
  cases o
  · exact ⟨A,F,D,E,h,rfl⟩
  · exact ⟨A,D,F,E,⟨h.c,h.d,h.a,h.b,h.g,h.h,h.e,h.f⟩,by unfold volume; ring⟩
  · exact ⟨E,F,D,A,⟨h.e,h.f,h.g,h.h,h.a,h.b,h.c,h.d⟩,by unfold volume; ring⟩
  · exact ⟨E,D,F,A,⟨h.g,h.h,h.e,h.f,h.c,h.d,h.a,h.b⟩,by unfold volume; ring⟩

lemma Shape.vol_pos (h : Shape B M W A F D E) : 0 < volume A F D E := by
  have := h.a.pos
  have := h.b.pos
  have := h.d.pos
  have := h.e.pos
  unfold volume
  positivity

lemma Shape.layer_cost (h : Shape B M W A F D E) (r : Level M P W)
    (l : Room M L) (b : MomentBudget M W K J T U C G Z)
    (hr : ∀ o : Seat, Ready (o.turn B.box) M W)
    (s : Sieve T P) (g : Sieve U P)
    (loss : (M:ℝ)^8*height M^20 ≤ K * volume A F D E^2)
    (hs : ∀ x ∈ S, Promising B.box J T U x) (o : Seat) :
    height M^2 * Pack.energy worth o.same S ≤ stackCost C G Z * volume A F D E^2 := by
  obtain ⟨X,Y,Z',T',hx,he⟩ := h.turn o
  have h0 : Ready B.box M W := hr .pq
  have h1 : (o.turn B).box = o.turn B.box := (o.turn_map B Segment.primes).symm
  have h2 : Ready (o.turn B).box M W := h1.symm ▸ hr o
  have h3 : Ready (o.turn (o.turn B).box) M W := by rw [h1,o.turn_turn]; exact h0
  have h4 := hx.second r l b h2 h3 s g (by rw [he]; exact loss)
  rw [he,h1] at h4
  apply le_trans (mul_le_mul_of_nonneg_left (o.energy_le r h0 s g hs L) (sq_nonneg _))
  rw [← mul_assoc,← pow_add]
  exact h4

lemma Shape.total_cost (h : Shape B M W A F D E) (r : Level M P W)
    (l : Room M L) (b : MomentBudget M W K J T U C G Z)
    (hr : ∀ o : Seat, Ready (o.turn B.box) M W)
    (s : Sieve T P) (g : Sieve U P)
    (loss : (M:ℝ)^8*height M^20 ≤ K * volume A F D E^2)
    (hs : ∀ x ∈ S, Promising B.box J T U x) :
    height M^2 * Pack.energy worth (Pack.meet anchorTag) S ≤
      4 * (stackCost C G Z * volume A F D E^2) := by
  apply le_trans (mul_le_mul_of_nonneg_left (tag_bound S) (sq_nonneg _))
  rw [mul_sum]
  apply (sum_le_sum fun i _ => h.layer_cost r l b hr s g loss hs (Seat.atEdge i)).trans
  simp

lemma large_room (M : ℕ) : Room M (Nat.factorial (M^6+1)) :=
  ⟨(Nat.lt_succ_self _).trans_le (Nat.self_le_factorial _),
    fun n hn hu => Nat.dvd_factorial hn (hu.trans (Nat.le_succ _))⟩

theorem Shape.extract (h : Shape B M W A F D E) (r : Level M P W)
    (b : MomentBudget M W K J T U C G Z)
    (hr : ∀ o : Seat, Ready (o.turn B.box) M W)
    (s : Sieve T P) (g : Sieve U P)
    (loss : (M:ℝ)^8*height M^20 ≤ K * volume A F D E^2)
    (hs : ∀ x ∈ S, Promising B.box J T U x)
    (hc : 0 < c)
    (first : c*volume A F D E^2 ≤ (K:ℝ)*height M^3 * ∑ x ∈ S, worth x) :
    ∃ R ⊆ S, tagsApart R ∧
      c^2*volume A F D E^2 ≤ 4*stackCost C G Z*K^2*height M^4*R.card := by
  let _ : NeZero (Nat.factorial (M^6+1)) := ⟨(Nat.factorial_pos _).ne'⟩
  have h0 := h.total_cost r (large_room M) b hr s g loss hs
  obtain ⟨R,hR,hp,hm⟩ := Pack.select worth (Pack.meet anchorTag) S worth_nonneg
    (fun _ => ⟨0,0,rfl⟩) (fun _ _ ⟨i,j,e⟩ => ⟨j,i,e.symm⟩)
  refine ⟨R,hR,fun x hx y hy he i hs => hp hx hy he ⟨i,i,congrArg (Prod.mk i) hs⟩,?_⟩
  have ht := pow_le_pow_left₀ (by positivity) first 2
  rw [mul_pow ((K:ℝ)*_) (∑ x ∈ S, worth x)] at ht
  have hu := ht.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hv := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ (K:ℝ)^2*height M^4*R.card)
  apply le_of_mul_le_mul_right _ (pow_pos h.vol_pos 2)
  exact le_trans (le_of_eq (by ring)) (hu.trans (le_trans (le_of_eq (by ring))
    (hv.trans_eq (by ring))))

end EG05
end
