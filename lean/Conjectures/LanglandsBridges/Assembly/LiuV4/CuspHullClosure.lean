import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspHullRegular
namespace LiuGlobalTransfer.Parabolic.Hull
open ICv MvPolynomial
set_option maxHeartbeats 5000000
variable {n : ℕ} {B : Type} [Field B]
def ZeroOn (S : Set (U n B)) (f : Poly n B) := ∀ x ∈ S, eval (coord x) f = 0
def HullSet (S : Set (U n B)) : Set (U n B) := {x | ∀ f, ZeroOn S f → eval (coord x) f = 0}
def Irr (S : Set (U n B)) := ∀ f g, ZeroOn S (f*g) → ZeroOn S f ∨ ZeroOn S g
def Closed (H : Subgroup (U n B)) := HullSet (H : Set (U n B)) ⊆ (H : Set (U n B))
theorem incl {S : Set (U n B)} : S ⊆ HullSet S := fun x h f hf => hf x h
theorem move {S T : Set (U n B)} {t : U n B → U n B} (m : Morph t)
    (h : ∀ x ∈ S, t x ∈ HullSet T) {x} (hx : x ∈ HullSet S) : t x ∈ HullSet T := by
  intro f hf
  obtain ⟨g,hg⟩ := m f
  apply (hg x).symm.trans
  exact hx g fun y hy => (hg y).trans (h y hy f hf)

def close (L : Subgroup (U n B)) : Subgroup (U n B) where
  carrier := HullSet (L : Set (U n B))
  one_mem' := incl L.one_mem
  inv_mem' := move inverse (fun _ hx => incl (L.inv_mem hx))
  mul_mem' := by
    intro x y hx hy
    exact move (right y) (fun a ha => move (left a) (fun b hb => incl (L.mul_mem ha hb)) hy) hx

theorem closed (L : Subgroup (U n B)) : Closed (close L) := by
  intro x hx f hf
  exact hx f fun y hy => hy f hf

theorem close_le {L Q : Subgroup (U n B)} (h : L ≤ Q) (cl : Closed Q) : close L ≤ Q := by
  intro x hx
  apply cl
  exact fun f hf => hx f fun y hy => hf y (h hy)
theorem close_normal {L Q : Subgroup (U n B)}
    (h : ∀ x ∈ Q, ∀ y ∈ L, x*y*x⁻¹ ∈ L) :
    ∀ x ∈ Q, ∀ y ∈ close L, x*y*x⁻¹ ∈ close L := by
  intro x hx y hy
  have m : Morph (fun t => x*t*x⁻¹) := by
    intro f
    obtain ⟨g,hg⟩ := right x⁻¹ f
    obtain ⟨r,hr⟩ := left x g
    exact ⟨r,fun a => (hr a).trans (hg (x*a))⟩
  exact move m (fun z hz => incl (h x hx z hz)) hy

theorem close_irr (L : Subgroup (U n B)) (h : Irr (L : Set (U n B))) :
    Irr (close L : Set (U n B)) := by
  intro f g fg
  rcases h f g (fun x hx => fg x (incl hx)) with a|a
  · exact Or.inl fun x hx => hx f a
  · exact Or.inr fun x hx => hx g a

theorem close_unip (L : Subgroup (U n B)) (h : ∀ x ∈ L, (x.val-1)^n=0) :
    ∀ x ∈ close L, (x.val-1)^n=0 := by
  intro x hx
  ext i j
  obtain ⟨f,hf⟩ := power (B:=B) (n:=n) n i j
  apply (hf x).symm.trans
  exact hx f fun y hy => (hf y).trans (by simp only [h y hy]; rfl)
#print axioms close_unip
end LiuGlobalTransfer.Parabolic.Hull
