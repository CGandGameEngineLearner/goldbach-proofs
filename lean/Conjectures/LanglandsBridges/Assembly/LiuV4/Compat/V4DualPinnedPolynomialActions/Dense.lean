-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.Dense in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob a7264612250bd3b6d755a4d8200fafcd7ca8ac55.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.ModelLines
namespace PinDense
noncomputable section
open FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial
variable {K : Type} [Field K] {n r : ℕ} {L G : Subgroup (MatGroup n K)}
    {T : TorusChart r G}

def ev (p : Reg n K) (x : MatGroup n K) := eval (entriesInv x) p
def left (x : MatGroup n K) (p : Reg n K) := bind₁ (PinnedPatch.left x) p

theorem ev_left (x y : MatGroup n K) (p : Reg n K) :
    ev (left x p) y = ev p (x*y) := PinnedPatch.shift x y p

def rev (p : Reg n K) : Reg n K := bind₁ (fun i => X (!i.1,i.2)) p

theorem ev_rev (x : MatGroup n K) (p : Reg n K) : ev (rev p) x = ev p x⁻¹ := by
  unfold ev rev
  rw [Orbit4.eval_bind]
  have e : (fun i : MatrixSlot n => eval (entriesInv x) (X (!i.1,i.2))) = entriesInv x⁻¹ := by
    funext i
    rcases i with ⟨b,u,v⟩
    cases b <;> simp [entriesInv]
  rw [e]

def right (x : MatGroup n K) (p : Reg n K) := rev (left x⁻¹ (rev p))

theorem ev_right (x y : MatGroup n K) (p : Reg n K) :
    ev (right x p) y = ev p (y*x) := by
  rw [right,ev_rev,ev_left,ev_rev,mul_inv_rev,inv_inv,inv_inv]

def hull (L : Subgroup (MatGroup n K)) : Subgroup (MatGroup n K) where
  carrier := {x | ∀ p, (∀ y ∈ L, ev p y = 0) → ev p x = 0}
  one_mem' := fun _ hp => hp 1 L.one_mem
  mul_mem' := by
    intro x y hx hy p hp
    rw [← ev_left]
    apply hy
    intro a ha
    rw [ev_left,← ev_right]
    apply hx
    intro b hb
    rw [ev_right]
    exact hp _ (L.mul_mem hb ha)
  inv_mem' := by
    intro x hx p hp
    rw [← ev_rev]
    apply hx
    intro a ha
    rw [ev_rev]
    exact hp _ (L.inv_mem ha)

theorem le_hull (L : Subgroup (MatGroup n K)) : L ≤ hull L :=
  fun x hx _ hp => hp x hx

theorem hull_le (hle : L ≤ G) (hc : ZClosed G) : hull L ≤ G :=
  fun x hx => hc x (fun p hp => hx p (fun y hy => hp y (hle hy)))

theorem hull_closed (L : Subgroup (MatGroup n K)) : ZClosed (hull L) :=
  fun _ hx p hp => hx p (fun _ hy => hy p hp)

theorem hull_irred (hl : ZIrreducible L) : ZIrreducible (hull L) := by
  have pull (f : Reg n K) (h : ∃ x ∈ hull L, ev f x ≠ 0) : ∃ x ∈ L, ev f x ≠ 0 := by
    obtain ⟨x,hx,hn⟩ := h
    by_contra! h0
    exact hn (hx f h0)
  intro f g hf hg
  obtain ⟨x,hx,h1,h2⟩ := hl f g (pull f hf) (pull g hg)
  exact ⟨x,le_hull L hx,h1,h2⟩


set_option maxHeartbeats 1500000 in
theorem generated_irred (S : Set (MatGroup n K))
    (h : ∀ x ∈ S, ∃ B : Subgroup (MatGroup n K), B ≤ Subgroup.closure S ∧
      x ∈ B ∧ ZIrreducible B) : ZIrreducible (Subgroup.closure S) := by
  let L := Subgroup.closure S
  let good (y : MatGroup n K) := ∀ p q : Reg n K, ev p 1 ≠ 0 → ev q y ≠ 0 →
    ∃ u ∈ L, ev p u ≠ 0 ∧ ev q u ≠ 0
  have step (x a : MatGroup n K) (hx : good x) (B : Subgroup (MatGroup n K))
      (hle : B ≤ L) (ha : a ∈ B) (hb : ZIrreducible B) : good (x*a) := by
    intro p q hp hq
    obtain ⟨u,hu,hpu,hqu⟩ := hx p (right a q) hp (by rw [ev_right]; exact hq)
    have hp' : ev (left u p) 1 ≠ 0 := by rw [ev_left,mul_one]; exact hpu
    have hq' : ev (left u q) a ≠ 0 := by rw [ev_left,← ev_right]; exact hqu
    obtain ⟨v,hv,h1,h2⟩ := hb (left u p) (left u q) ⟨1,B.one_mem,hp'⟩ ⟨a,ha,hq'⟩
    exact ⟨u*v,L.mul_mem hu (hle hv),by rw [← ev_left]; exact h1,by rw [← ev_left]; exact h2⟩
  have all (y : MatGroup n K) (hy : y ∈ L) : good y := by
    refine Subgroup.closure_induction_right (s := S) (p := fun z _ => good z)
      (fun _ _ hp hq => ⟨1,L.one_mem,hp,hq⟩) ?_ ?_ hy
    · intro x _ a ha hx
      obtain ⟨B,hle,hb,hi⟩ := h a ha
      exact step x a hx B hle hb hi
    · intro x _ a ha hx
      obtain ⟨B,hle,hb,hi⟩ := h a ha
      exact step x a⁻¹ hx B hle (B.inv_mem hb) hi
  rintro p q ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
  obtain ⟨u,hu,h1,h2⟩ := all (x⁻¹*y) (L.mul_mem (L.inv_mem hx) hy) (left x p) (left x q)
    (by rw [ev_left,mul_one]; exact hp) (by rw [ev_left,mul_inv_cancel_left]; exact hq)
  rw [ev_left] at h1 h2
  exact ⟨x*u,L.mul_mem hx hu,h1,h2⟩





variable [IsAlgClosed K]
def pos (T : TorusChart r G) (H : Weight r →+ ℤ) :=
  {a | Positive T G a ∧ 0 < H a}

/- Adapted from FL.roots_in_levi. The subgroup need not be reductive. -/
set_option maxHeartbeats 1500000 in
theorem all_positive (hg : GeomReductive G) (hl : L ≤ G)
    (height : Weight r →+ ℤ) (hr : ∀ x, Positive T G x → height x ≠ 0)
    (ht : ∀ a, extreme (pos T height) a → Positive T L a ∧ ∃ b, CorootIn T L a b) :
    ∀ x, Positive T G x → Positive T L x := by
  classical
  let P := pos T height
  let both := fun a => Positive T L a ∧ Positive T L (-a)
  let M := {a ∈ P | ¬ both a}
  let S := P ∪ (fun x => -x) '' P
  have hf : P.Finite := (finite_occurs T G).subset (fun _ hx => positive_occurs hx.1)
  have hp : ∀ a ∈ P, 0 < height a := fun _ hx => hx.2
  have hgneg {a} (ha : Positive T G a) : Positive T G (-a) :=
    pos_neg T (L := G) (reflection_exists hg T).coroot ha
  have cov (x) (hx : Positive T G x) : x ∈ P ∨ -x ∈ P := by
    rcases lt_or_gt_of_ne (hr x hx) with hn|hn
    · exact Or.inr ⟨hgneg hx,by rw [map_neg]; exact neg_pos.mpr hn⟩
    · exact Or.inl ⟨hx,hn⟩
  have iffS (x) : x ∈ S ↔ Positive T G x := by
    constructor
    · rintro (hx|⟨y,hy,rfl⟩)
      · exact hx.1
      · exact hgneg hy.1
    · intro hx
      exact (cov x hx).imp_right fun h => ⟨-x,h,neg_neg x⟩
  have red := roots_reduced T hg.2.1 hg.1 (fun {_} {_} hu => PinLines.full hg hu)
  have emp : M = ∅ := by
    refine no_missing P M height hf hp (fun _ h => h.1)
      (fun _ ha _ hb => red _ ha.1 _ hb.1) ?_
    intro a ha
    obtain ⟨hal,d,hd⟩ := ht a ha
    let e := reflection a d hd.1
    have sq : ∀ x, e (e x) = x := reflWeight_sq hd.1
    have hh (x) (hx : Positive T L x) : Positive T L (e x) := reflect_positive T le_rfl hd hx
    have eqn : e a = -a := reflection_self hd.1
    have hboth : both a := ⟨hal,by rw [← eqn]; exact hh a hal⟩
    refine ⟨e,eqn,onto_of_square e M sq ?_,onto_of_square e S sq ?_⟩
    · intro x hx
      have hxg := reflect_positive T hl hd hx.1.1
      refine ⟨?_,?_⟩
      · rcases cov (e x) hxg with h|h
        · exact h
        have he : x + -(e x) = pairing x d • a := by
          change x + -(x - pairing x d • a) = pairing x d • a
          abel
        have hsum := congrArg height he
        rw [map_add,map_zsmul,zsmul_eq_mul] at hsum
        have hpos : 0 < pairing x d := by
          have hgt := add_pos (hp x hx.1) (hp _ h)
          rw [hsum] at hgt
          exact pos_of_mul_pos_left hgt (hp a ha.1).le
        exact False.elim (hx.2 ((ha.2 x _ hx.1 h _ hpos he).symm ▸ hboth))
      · intro h
        have h1 := hh _ h.1
        have h2 := hh _ h.2
        rw [sq] at h1
        rw [map_neg,sq] at h2
        exact hx.2 ⟨h1,h2⟩
    · intro x hx
      exact (iffS _).mpr (reflect_positive T hl hd ((iffS _).mp hx))
  have covers (x) (hx : x ∈ P) : both x := by
    by_contra hn
    have : x ∈ M := ⟨hx,hn⟩
    rw [emp] at this
    exact this
  intro x hx
  rcases cov x hx with h|h
  · exact (covers x h).1
  · simpa only [neg_neg] using (covers _ h).2
