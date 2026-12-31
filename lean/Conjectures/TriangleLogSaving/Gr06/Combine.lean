import Conjectures.TriangleLogSaving.Gr06.Table

-- Uses the pool injection from our GQ05 Table, adapted from our GL06 Table.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PairV
open EngineV Crown

private lemma rollGrid {I : Type} [Fintype I] [DecidableEq I] {T M : ℕ} (z : I → ℕ)
    (a : I) (x : ℕ) : z ∈ grid I T M → x ∈ cells T M → repl a z x ∈ grid I T M :=
  fun hz hx => repl_grid hz a hx

private lemma fixedX (v : V) (z : Var → ℕ) (a b : ℕ) (i : Fin 7) :
    X (sample v (repl (.base i) (repl .roll z a) b)) i =
      X (sample v (repl (.base i) z b)) i := by
  have h : vec .roll ⟨i.val+5, by omega⟩ = 0 := by fin_cases i <;> rfl
  simp only [X,move,ite_true,shiftSample v z .roll,h,zero_mul,add_zero]
  simp [repl]

theorem combine {T : ℕ} (ht : 1 ≤ T) (z : Var → ℕ) (x y : ℕ) (c : ℝ) :
    z ∈ grid Var T wheel → x ∈ cells T wheel → y ∈ cells T wheel →
    let N := scale*T
    let Z := repl Var.roll z x
    let W := repl Var.roll z y
    let v := sample (model T) Z
    let u := sample (model T) W
    let D₀ := arms (sample (model T) z)
    let F := fun (i : Fin 7) (a : ℕ) => (cells T wheel).filter
        (fun b => rowok T i (repl (.base i) (repl .roll z a) b))
    x ≠ y → (∀ t ∈ D₀, ∀ r ∈ D₀, ((y:ℤ)-x) ∣ t-r → t=r) →
    (∀ i : Fin 7, c*N ≤ ((F i x ∩ F i y).card:ℝ) * root N^(if i.val < 4 then 20 else 78)) →
    H v + S v = H u + S u ∧ D v = D u ∧ S v ≠ S u ∧
    (∀ t ∈ arms v, ∀ r ∈ arms v, (S u-S v) ∣ t-r → t=r) ∧
    ∀ i : Fin 7, c*N ≤ ((pool T Z i ∩ pool T W i).card:ℝ) * root N^(if i.val < 4 then 20 else 78) := by
  have hp := @rollGrid Var _ _ T wheel z .roll x
  have hpool := @poolsize T (repl .roll z x) ht
  generalize (repl .roll z x ∈ grid Var T wheel) = Q at hp hpool
  generalize (z ∈ grid Var T wheel) = R at hp ⊢
  intro hz hx _ N Z W v u D₀ F hxy hsep hcount
  have hd (a : ℕ) : D (sample (model T) (repl .roll z a)) = D (sample (model T) z) := by
    funext i
    simp [D,shiftSample,vec]
  have diff : S u - S v = (y:ℤ)-x := by
    simp [S,u,v,Z,W,shiftSample,vec]
  refine ⟨?_,(hd x).trans (hd y).symm,by omega,?_,?_⟩
  · simp [H,S,u,v,Z,W,shiftSample,vec]
    ring
  · rw [diff,show arms v = D₀ by simp only [v,Z,arms,hd,D₀]]
    exact hsep
  intro i
  let f (b : ℕ) := (X (sample (model T) (repl (.base i) Z b)) i).toNat
  have inj : Set.InjOn f (F i x) := by
    apply card_image_iff.mp
    exact hpool (hp hz hx) i
  have sub : (F i x ∩ F i y).image f ⊆ pool T Z i ∩ pool T W i := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hb₁,hb₂⟩ := mem_inter.mp hb
    refine mem_inter.mpr ⟨mem_image.mpr ⟨b,hb₁,rfl⟩,mem_image.mpr ⟨b,hb₂,?_⟩⟩
    simp only [W,Z,f,fixedX]
  have hcard := card_le_card sub
  rw [card_image_of_injOn (inj.mono (show (↑(F i x ∩ F i y) : Set ℕ) ⊆ ↑(F i x) from
    fun _ h => (mem_inter.mp h).1))] at hcard
  refine (hcount i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) ?_)
  unfold root
  positivity

end PairV
