import Conjectures.TriangleLogSaving.Eg05.Moment
import Conjectures.TriangleLogSaving.Eg05.Packing

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05

abbrev Walk := ℕ × Seed
abbrev Double := Σ _ : ℕ × ℕ, Seed × Seed

def worth (x : Walk) := weight x.2

lemma worth_nonneg (x : Walk) : 0 ≤ worth x := weight_nonneg _

structure Promising (V : Box) (J T U : Finset ℕ) (p : Walk) : Prop where
  prime : p.1 ∈ J
  point : p.2 ∈ V.points
  first : Divides p.1 p.2
  rest : (p.1:ℤ) ∣ (lift p.2).Rr ∧ (p.1:ℤ) ∣ (lift p.2).Sg
  row : ∃ t ∈ T, (t:ℤ) ∣ (lift p.2).P
  col : ∃ t ∈ U, (t:ℤ) ∣ (lift p.2).Q

def Seat.tag (o : Seat) (p : Walk) :=
  (stem (o.turn p.2),labelX p.1 (o.turn p.2),labelY p.1 (o.turn p.2))
def Seat.same (o : Seat) (p q : Walk) := o.tag p = o.tag q
def clashAny (p q : Walk) := ∃ i : Fin 4, (Seat.atEdge i).same p q

variable {M P W A F D E K L : ℕ} {T U J : Finset ℕ} {S : Finset Walk} {V : Box}
  {o : Seat} {x y : Walk} {B : Oct Segment}

lemma Seat.inj (o : Seat) : Function.Injective (o.turn (R:=ℕ)) :=
  Function.LeftInverse.injective o.turn_turn

lemma Seat.weight (o : Seat) (x : Seed) : EG05.weight (o.turn x) = EG05.weight x := by
  cases o <;> simp only [turn,Oct.col,Oct.row,EG05.weight,stem,load,twig,mass3,mass2] <;> ring

lemma Promising.divides (h : Promising V J T U x) (o : Seat) :
    Divides x.1 (o.turn x.2) := by
  have he : lift (o.turn x.2) = o.turn (lift x.2) := by cases o <;> rfl
  change ((x.1:ℤ) ∣ (lift (o.turn x.2)).P ∧ (x.1:ℤ) ∣ (lift (o.turn x.2)).Q)
  rw [he]
  cases o <;> simp only [Seat.turn,Oct.row_P,Oct.row_Q,Oct.row_Sg,Oct.row_Rr,
    Oct.col_P,Oct.col_Q,dvd_neg]
  all_goals first | exact h.first | exact ⟨h.first.1,h.rest.2⟩ | exact ⟨h.rest.1,h.first.2⟩ | exact h.rest

lemma Promising.eligible (h : Promising V J T U x) (o : Seat) :
    o.turn x.2 ∈ (o.turn V).eligible x.1 :=
  mem_eligible.mpr ⟨(o.turn_mem _ _).mpr h.point,h.divides o⟩

lemma Promising.mark (h : Promising V J T U x) (o : Seat)
    (r : Level M P W) (a : Ready V M W) (s : Sieve T P) (g : Sieve U P) :
    1 ≤ o.mark T U x.1 (o.turn x.2) := by
  have hx := o.turn_layer (a.layer h.point)
  apply o.mark_hit s g r hx
  · have he : lift (o.turn (o.turn x.2)) = lift x.2 := congrArg lift (o.turn_turn _)
    rw [he]
    exact h.row
  · have he : lift (o.turn (o.turn x.2)) = lift x.2 := congrArg lift (o.turn_turn _)
    rw [he]
    exact h.col

def doubles (V : Box) (J : Finset ℕ) : Finset Double :=
  (J ×ˢ J).sigma fun m => clash (V.eligible m.1) (V.eligible m.2)

def reward (L : ℕ) (f : Mark) (z : Double) :=
  if Link L z.1.1 z.1.2 z.2 then f z.1.1 z.2.1 * shared z.2 else 0

lemma reward_sum (V : Box) (J : Finset ℕ) (L : ℕ) (f : Mark) :
    (∑ z ∈ doubles V J, reward L f z) = stack V J L f plain := by
  rw [doubles,sum_sigma,sum_product]
  simp only [reward,stack,plain,mul_one]

def Seat.dual (o : Seat) (p : Walk × Walk) : Double :=
  ⟨(p.1.1,p.2.1),o.turn p.1.2,o.turn p.2.2⟩

lemma Seat.dual_inj (o : Seat) : Function.Injective o.dual := by
  let F := fun z : Double => ((z.1.1,o.turn z.2.1),(z.1.2,o.turn z.2.2))
  apply Function.LeftInverse.injective (g:=F)
  intro p
  cases o <;> rfl

lemma Seat.dual_mem (h : Promising V J T U x) (g : Promising V J T U y)
    (hs : o.same x y) :
    o.dual (x,y) ∈ doubles (o.turn V) J :=
  mem_sigma.mpr ⟨mem_product.mpr ⟨h.prime,g.prime⟩,
    mem_clash.mpr ⟨⟨h.eligible o,g.eligible o⟩,congrArg Prod.fst hs⟩⟩

lemma Seat.dual_link (hs : o.same x y) (L : ℕ) :
    Link L x.1 y.1 (o.turn x.2,o.turn y.2) := by
  have he := congrArg Prod.snd hs
  simp only [tag,Prod.mk.injEq] at he
  simp only [Link,he.1,he.2,sub_self,Int.cast_zero,and_self]

lemma Seat.pair_cost (r : Level M P W) (a : Ready V M W)
    (s : Sieve T P) (g : Sieve U P) (h : Promising V J T U x)
    (hs : o.same x y) (L : ℕ) :
    worth x * worth y ≤ height M^2 * reward L (o.mark T U) (o.dual (x,y)) := by
  have he : stem (o.turn x.2) = stem (o.turn y.2) := congrArg Prod.fst hs
  have ha := (o.turn_layer (a.layer h.point)).anchor_le
  rw [he] at ha
  have hh := mul_le_mul ha (h.mark o r a s g) zero_le_one (sq_nonneg _)
  rw [mul_one] at hh
  rw [reward,dual,ite_eq_left (dual_link hs L),worth,worth,← o.weight x.2,← o.weight y.2,
    show EG05.weight (o.turn y.2) = mass2 (stem (o.turn y.2)) * load (twig (o.turn y.2)) from rfl,shared]
  convert mul_le_mul_of_nonneg_right hh (mul_nonneg (weight_nonneg (o.turn x.2))
    (load_nonneg (twig (o.turn y.2)))) using 1 <;> ring

lemma inject_sum_le {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (e : α → β) (f : α → ℝ) (g : β → ℝ) (hg : ∀ y ∈ T, 0 ≤ g y)
    (hi : Set.InjOn e ↑S) (hs : ∀ x ∈ S, e x ∈ T) (hf : ∀ x ∈ S, f x ≤ g (e x)) :
    ∑ x ∈ S, f x ≤ ∑ y ∈ T, g y := by
  have h : S.image e ⊆ T := image_subset_iff.mpr hs
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h (fun y hy _ => hg y hy))
  rw [sum_image hi]
  exact sum_le_sum hf

lemma pack_sum (S : Finset Walk) (o : Seat) :
    Pack.energy worth o.same S =
      ∑ p ∈ (S ×ˢ S).filter (fun p => o.same p.1 p.2), worth p.1 * worth p.2 := by
  simp only [Pack.energy,Pack.load,sum_filter,sum_product,mul_sum,mul_ite,mul_zero]

lemma Seat.energy_le (o : Seat) (r : Level M P W) (a : Ready V M W)
    (s : Sieve T P) (g : Sieve U P) (h : ∀ x ∈ S, Promising V J T U x) (L : ℕ) :
    Pack.energy worth o.same S ≤ height M^2 * stack (o.turn V) J L (o.mark T U) plain := by
  rw [pack_sum,← reward_sum,mul_sum]
  apply inject_sum_le _ _ o.dual
  · intro z _
    apply mul_nonneg (sq_nonneg _)
    unfold reward
    split
    · exact mul_nonneg (o.mark_nonneg _ _ _ _) (shared_nonneg _)
    · exact le_rfl
  · exact o.dual_inj.injOn
  · intro p hp
    obtain ⟨hh,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hh
    exact dual_mem (h _ hx) (h _ hy) he
  · intro p hp
    obtain ⟨hh,he⟩ := mem_filter.mp hp
    exact pair_cost r a s g (h _ (mem_product.mp hh).1) he _

end EG05
end
