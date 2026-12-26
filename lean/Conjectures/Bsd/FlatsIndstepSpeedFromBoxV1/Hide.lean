import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Dyadic

/-
Cost rules for hiding variables and moving across a wire.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Hide.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-! Hiding variables in PaidV3. -/

namespace Conjectures.Bsd.PatchUpperFaithfulV3.V3

namespace EViewV3

variable {S X Y : Type}

theorem le_def {V W : EViewV3 S X} :
    V.le W ↔ ∀ ⦃p : S⦄ ⦃x y : X⦄, W.rel p x y → V.rel p x y := Iff.rfl

theorem rel_comap {V : EViewV3 S X} {f : Y → X} {p : S} {x y : Y} :
    (V.comap f).rel p x y ↔ V.rel p (f x) (f y) := Iff.rfl

theorem rel_pi {I : Type} [Finite I] {B : I → Type} {V : ∀ i, EViewV3 S (B i)}
    {p : S} {x y : ∀ i, B i} :
    (EViewV3.pi V).rel p x y ↔ ∀ i, (V i).rel p (x i) (y i) := Iff.rfl

end EViewV3

namespace PaidV3

variable {k : ℕ}

variable {X : Type} [Finite X] {V : EViewV3 (PointV3 k) X} {f g : X → ℚ} {a : ℝ}

theorem const (c : ℚ) : PaidV3 V (fun _ => c) 0 := .here 0 (fun _ _ _ => rfl)

theorem congr (h : PaidV3 V f a) (e : ∀ x, f x = g x) : PaidV3 V g a :=
  funext e ▸ h

theorem mul_left (h : PaidV3 V f a) (c : ℚ) : PaidV3 V (fun x => c * f x) a := by
  simpa using (const c).mul h

theorem weaker (h : PaidV3 V f a) {W : EViewV3 (PointV3 k) X} (le : V.le W) :
    PaidV3 W f a :=
  h.pull id le

theorem prod {I : Type} [Fintype I] {f : I → X → ℚ} {cost : I → ℝ}
    (h : ∀ i, PaidV3 V (f i) (cost i)) : PaidV3 V (fun x => ∏ i, f i x) (∑ i, cost i) := by
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => simpa using (const (V := V) 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

end PaidV3

end Conjectures.Bsd.PatchUpperFaithfulV3.V3

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed

variable {k : ℕ} {X : Type} [Finite X] {V : EViewV3 (PointV3 k) X}

/-- Fee for summing out variables hidden at the stated sites. -/
structure Hide {Y : Type} (W : EViewV3 (PointV3 k) Y) (fee : ℝ) : Prop where
  sum {X : Type} [Finite X] {V : EViewV3 (PointV3 k) X} [Fintype Y] {f : X × Y → ℚ} {c : ℝ} :
    PaidV3 (V.prod W) f c → PaidV3 V (fun x => ∑ y, f (x, y)) (c + fee)

namespace Hide
variable {Y Z : Type} {U : EViewV3 (PointV3 k) Y} {W : EViewV3 (PointV3 k) Z} {a b : ℝ}

theorem free [Fintype Y] {f : X × Y → ℚ} {c : ℝ}
    (h : Hide U 0) (p : PaidV3 (V.prod U) f c) : PaidV3 V (fun x => ∑ y, f (x, y)) c :=
  by simpa using h.sum p

theorem mono (h : Hide U a) (le : a ≤ b) : Hide U b :=
  ⟨fun p => (h.sum p).mono (by gcongr)⟩

theorem edge (p q : PointV3 k) (Y : Type) :
    Hide (jointV3 p q Y) (dist p q * Nat.clog 2 (Nat.card Y)) where
  sum {X} _ {V} _ {f c} h := by
    have t : PaidV3 (V.prod (EViewV3.pi fun _ : Unit => jointV3 p q Y))
        (fun z => f (z.1, z.2 ())) c :=
      h.pull _ (fun _ _ _ j => ⟨j.1, j.2 ()⟩)
    have r := PaidV3.wires _ _ t
    rw [Fintype.sum_unique] at r
    apply r.congr
    intro x
    let : DecidableEq Unit := Classical.typeDecidableEq _
    exact Fintype.sum_equiv ⟨fun z => z (), fun y _ => y, fun _ => rfl, fun _ => rfl⟩
      _ _ (fun _ => rfl)

theorem atom (p : PointV3 k) (Y : Type) : Hide (EViewV3.atom p Y) 0 := by
  have r : Hide (jointV3 p p Y) 0 := by
    simpa only [dist_self, zero_mul] using edge p p Y
  have h : ∀ (V W : EViewV3 (PointV3 k) Y), V.rel = W.rel → V = W := by
    rintro ⟨v, _, _⟩ ⟨w, _, _⟩ e
    cases (show v = w from e)
    rfl
  have eq : jointV3 p p Y = EViewV3.atom p Y := by
    apply h; funext s x y
    exact propext and_self_iff
  rwa [eq] at r

theorem via (h : Hide U a) (e : Y ≃ Z) (le : (W.comap e).le U) :
    Hide W a where
  sum {X} _ {V} _ {f c} p := by
    let := Fintype.ofEquiv Z e.symm
    have t : PaidV3 (V.prod U) (fun z => f (z.1, e z.2)) c :=
      p.pull _ (fun _ _ _ j => ⟨j.1, le j.2⟩)
    exact (h.sum t).congr (fun _ => Fintype.sum_equiv e _ _ (fun _ => rfl))

theorem prod [Finite Y] [Finite Z] (h : Hide U a) (g : Hide W b) :
    Hide (U.prod W) (a + b) where
  sum {X} _ {V} yz {f c} p := by
    let := Fintype.ofFinite Y
    let := Fintype.ofFinite Z
    have t : PaidV3 ((V.prod U).prod W) (fun z => f (z.1.1, z.1.2, z.2)) c :=
      p.pull _ (fun _ _ _ j => ⟨j.1.1, j.1.2, j.2⟩)
    rw [add_comm a b, ← add_assoc]
    refine (h.sum (g.sum t)).congr ?_
    intro x
    symm
    rw [Subsingleton.elim yz (instFintypeProd Y Z)]
    exact Fintype.sum_prod_type (fun z => f (x, z))

open scoped Classical

theorem pi {ι : Type} [Fintype ι] {Y : ι → Type} [∀ i, Finite (Y i)]
    {U : ∀ i, EViewV3 (PointV3 k) (Y i)} {fee : ι → ℝ}
    (h : ∀ i, Hide (U i) (fee i)) :
    Hide (EViewV3.pi U) (∑ i, fee i) := by
  cases isEmpty_or_nonempty ι
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    refine (atom (k := k) 0 _).via (Equiv.refl _) ?_
    exact fun _ _ _ _ i => isEmptyElim i
  · let i : ι := Classical.ofNonempty
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    refine ((h i).prod (pi (fun j : {j // j ≠ i} => h j.val))).via
      (Equiv.piSplitAt i Y).symm ?_
    rw [EViewV3.le_def]
    simp only [EViewV3.rel_comap, EViewV3.rel_pi, Equiv.piSplitAt_symm_apply]
    intro _ _ _ h' j
    by_cases e : j = i
    · subst j
      simpa [EViewV3.rel_comap] using h'.1
    · simpa [e, EViewV3.rel_comap] using h'.2 ⟨j, e⟩
termination_by Fintype.card ι
decreasing_by
  exact Fintype.card_subtype_lt (x := i) (fun h => h rfl)

theorem piZero {ι : Type} [Finite ι] {Y : ι → Type} [∀ i, Finite (Y i)]
    {U : ∀ i, EViewV3 (PointV3 k) (Y i)} (h : ∀ i, Hide (U i) 0) :
    Hide (EViewV3.pi U) 0 := by
  let := Fintype.ofFinite ι
  simpa using pi h

end Hide

/-- Pay for an equality test. -/
theorem paidEq (p q : PointV3 k) {Y : Type} [Finite Y] [DecidableEq Y]
    {u v : X → Y} (hu : V.Has p u) (hv : V.Has q v) :
    PaidV3 V (fun x => if u x = v x then 1 else 0)
      (dist p q * Nat.clog 2 (Nat.card Y)) := by
  let W := V.prod (jointV3 p q Y)
  have i : PaidV3 W (fun z => if u z.1 = z.2 then 1 else 0) 0 :=
    .here p (fun x y r => by rw [hu r.1, show x.2 = y.2 from r.2.1 rfl])
  have j : PaidV3 W (fun z => if z.2 = v z.1 then 1 else 0) 0 :=
    .here q (fun x y r => by rw [hv r.1, show x.2 = y.2 from r.2.2 rfl])
  let := Fintype.ofFinite Y
  simpa using (Hide.edge p q Y).sum (i.mul j)

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed
