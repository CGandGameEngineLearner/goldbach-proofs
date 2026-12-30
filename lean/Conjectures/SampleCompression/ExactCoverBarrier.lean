import Mathlib
import Conjectures.SampleCompression.HsGroupedColumnWitness

/- W6-G9l. Uses HS3 by wswaq, sub_92fe1c3249e0996ba510982d15652f04. Recover a hidden row using singleton groups. -/
namespace SCG9lVProof
open Finset
variable {X I : Type}

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Learner (X : Type) := Sample X → X → Bool
def Fits (f : X → Bool) (S : Sample X) : Prop := ∀ p ∈ S, f p.1 = p.2
def Realizable (H : Set (X → Bool)) (S : Sample X) : Prop := ∃ f ∈ H, Fits f S
def Proper (H : Set (X → Bool)) (L : Learner X) : Prop :=
  ∀ S, Realizable H S → L S ∈ H ∧ Fits (L S) S
def Exact (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ D : Learner X, Proper H D ∧
    ∀ S, Realizable H S → ∃ T ⊆ S, T.card ≤ k ∧ Fits (D T) S

/-- Off the chosen messages, a table may output anything. -/
def Menu (H : Set (X → Bool)) (k : ℕ) (D : I → Learner X) : Prop :=
  ∀ S, Realizable H S → ∃ i : I, ∃ T ⊆ S, T.card ≤ k ∧ D i T ∈ H ∧ Fits (D i T) S

theorem coverMenu {A : I → Set (X → Bool)} {k : ℕ} (h : ∀ i, Exact (A i) k) :
    ∃ D : I → Learner X, Menu (⋃ i, A i) k D := by
  classical
  unfold Exact at h
  choose D hD using h
  refine ⟨D, ?_⟩
  rintro S ⟨f,hf,hS⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hf
  obtain ⟨T,hT,hc,ht⟩ := (hD i).2 S ⟨f,hi,hS⟩
  have hp := ((hD i).1 T ⟨f,hi,fun p hx => hS p (hT hx)⟩).1
  exact ⟨i,T,hT,hc,Set.mem_iUnion.mpr ⟨i,hp⟩,ht⟩

end SCG9lVProof

namespace SCG9lVProof
open Finset HiddenTests

theorem noMenu {Y I : Type} [Fintype I] {H : Set (Y → Bool)} {Bs : Finset (Finset Y)}
    {k M m : ℕ} (hk : 1 ≤ k) (hd : dataOK Y H Bs k) (hh : hides Y H Bs k M)
    (hI : Fintype.card I ≤ M) (hm : m < k) (D : I → Learner (groups Y Bs k)) :
    ¬ Menu (HiddenTests.lift Y H Bs k) m D := by
  classical
  intro hD
  obtain ⟨B₀,hB₀,_⟩ := hh (fun _ => ∅) (by simp)
  obtain ⟨F,hF,hc,_⟩ := (hd.1 B₀ hB₀).2.2
  obtain ⟨y₀,hy₀⟩ := card_pos.mp (lt_of_lt_of_le (show 0 < k from hk) hc)
  let X := groups Y Bs k
  let admissible (y : Y) := ∃ B ∈ Bs, y ∈ B
  let single (y : Y) (h : admissible y) : X :=
    ⟨{y},singleton_nonempty _,by simpa using hk,by
      obtain ⟨B,hb,hy⟩ := h
      exact ⟨B,hb,singleton_subset_iff.mpr hy⟩⟩
  let point (y : Y) : X × Bool :=
    (if h : admissible y then single y h else single y₀ ⟨B₀,hB₀,hF hy₀⟩, false)
  have val (y : Y) (h : admissible y) : (point y).1.val = {y} := by
    simp [point,h,single]
  let G := HiddenTests.lift Y H Bs k
  let recover (g : X → Bool) : Y → Bool :=
    if hg : g ∈ G then Classical.choose (show ∃ u ∈ H,
      ∀ A : X, g A = true ↔ ∃ y ∈ A.val, u y = true from hg) else fun _ => false
  have recProp (g : X → Bool) (hg : g ∈ G) :
      recover g ∈ H ∧ ∀ A : X, g A = true ↔ ∃ y ∈ A.val, recover g y = true := by
    unfold recover
    rw [dite_eq_left hg]
    exact Classical.choose_spec (show ∃ u ∈ H,
      ∀ A : X, g A = true ↔ ∃ y ∈ A.val, u y = true from hg)
  let menu (E : Finset Y) := univ.image fun i : I => recover (D i (E.image point))
  obtain ⟨B,hB,t,ht,hzero,hmiss⟩ := hh menu (fun _ => card_image_le.trans
    ((card_univ (α := I)).le.trans hI))
  let g : X → Bool := fun A => decide (∃ y ∈ A.val, t y = true)
  have hg : g ∈ G := ⟨t,ht,fun _ => decide_eq_true_iff⟩
  have hfit : Fits g (B.image point) := by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    change decide (∃ z ∈ (point y).1.val, t z = true) = false
    simp [val y ⟨B,hB,hy⟩, hzero y hy]
  obtain ⟨i,T,hT,hsize,hG,hfull⟩ := hD (B.image point) ⟨g,hg,hfit⟩
  obtain ⟨E,hE,he⟩ := subset_image_iff.mp hT
  have inj : Set.InjOn point ↑E := by
    intro x hx y hy hxy
    have eq := congrArg (fun p : X × Bool => p.1.val) hxy
    rw [val x ⟨B,hB,hE hx⟩,val y ⟨B,hB,hE hy⟩] at eq
    exact singleton_injective eq
  have hsmall : E.card < k := by
    rw [← card_image_of_injOn inj, he]
    exact hsize.trans_lt hm
  obtain ⟨hu,heval⟩ := recProp (D i T) hG
  have hu0 : ∀ y ∈ B, recover (D i T) y = false := by
    intro y hy
    have hz : D i T (point y).1 = false := hfull _ (mem_image_of_mem point hy)
    have hz' := heval (point y).1
    rw [val y ⟨B,hB,hy⟩, hz] at hz'
    simpa using hz'.symm
  have eqt : recover (D i T) = t :=
    ((hd.1 B hB).2.1.1).unique ⟨hu,hu0⟩ ⟨ht,hzero⟩
  exact hmiss E hE hsmall (mem_image.mpr ⟨i,mem_univ _,by rw [he,eqt]⟩)

theorem noUniformCover :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ M : ℕ, 1 ≤ M →
    ∃ (X : Type) (_ : Finite X) (G : Set (X → Bool)), vc X G d ∧
      ∀ (I : Type) [Fintype I], Fintype.card I ≤ M → ∀ m < 2^(d/50),
        (∀ D : I → Learner X, ¬ Menu G m D) ∧
        (∀ A : I → Set (X → Bool), G = (⋃ i, A i) → ¬ ∀ i, Exact (A i) m) := by
  classical
  obtain ⟨d₀,hs⟩ := Conjectures.SampleCompression.HsGroupedColumnWitness
  refine ⟨d₀,?_⟩
  intro d hd M hM
  let k := 2^(d/50)
  obtain ⟨Y,fy,H,Bs,hdata,hvc,hh⟩ := hs d hd M hM
  let X := groups Y Bs k
  have fin : Finite X := by unfold X groups; infer_instance
  refine ⟨X,fin,HiddenTests.lift Y H Bs k,hvc,?_⟩
  intro I _ hi m hm
  have hk : 1 ≤ k := Nat.pow_pos (by decide)
  have h := noMenu hk hdata hh hi hm
  refine ⟨h,?_⟩
  intro A heq hall
  obtain ⟨D,hD⟩ := coverMenu hall
  apply h D
  rw [heq]
  exact hD
end SCG9lVProof

theorem Conjectures.SampleCompression.ExactCoverBarrier : (by
  classical
  let fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ p ∈ S, f p.1 = p.2
  let real {X : Type} (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ f ∈ H, fits f S
  let proper {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ S, real H S → D S ∈ H ∧ fits (D S) S
  let scheme {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool)
      (k : ℕ) : Prop :=
    proper H D ∧ ∀ S, real H S → ∃ T ⊆ S, T.card ≤ k ∧ fits (D T) S
  let has {X : Type} (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ D : Finset (X × Bool) → X → Bool, scheme H D k
  let menu {X I : Type} (H : Set (X → Bool)) (k : ℕ)
      (D : I → Finset (X × Bool) → X → Bool) : Prop :=
    ∀ S, real H S → ∃ i : I, ∃ T ⊆ S, T.card ≤ k ∧ D i T ∈ H ∧ fits (D i T) S
  let vc (X : Type) (G : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ T : Finset X, (∀ f : X → Bool, ∃ h ∈ G, ∀ x ∈ T, h x = f x) → T.card ≤ d
  exact ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ M : ℕ, 1 ≤ M →
    ∃ (X : Type) (_ : Finite X) (G : Set (X → Bool)), vc X G d ∧
      ∀ (I : Type) [Fintype I], Fintype.card I ≤ M → ∀ m < 2^(d/50),
        (∀ D : I → Finset (X × Bool) → X → Bool, ¬ menu G m D) ∧
        (∀ A : I → Set (X → Bool), G = (⋃ i, A i) → ¬ ∀ i, has (A i) m)) := by
  dsimp only
  exact SCG9lVProof.noUniformCover
