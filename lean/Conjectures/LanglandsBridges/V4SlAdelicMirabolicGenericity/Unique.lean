import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Avg
import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Layer
import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Mean
import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Good

namespace MG

variable {A : Type} [CommRing A] {n : ℕ}

theorem rootAdd (j : Fin n) (i : Fin j.val) (a b : A) :
    root j i (a+b) = root j i a * root j i b := by
  unfold root
  rw [← colAdd,Pi.single_add]

theorem topLayer (g : G A n) (l : ℕ) (hl : n ≤ l+1) (hg : T l g) : g = 1 := by
  apply Units.ext
  ext i j
  exact hg.2 i j (by omega)

theorem endLayer {j : Fin n} (hj : 0 < j.val) (x : G A n) (hx : T (j.val-1) x) :
    Layer j.val j.val x := by
  refine ⟨hx.1,?_⟩
  intro i h hi
  rcases hi with hi|hi
  · exact hx.2 i h (by omega)
  · exact hx.1 i h (by omega)

theorem rootT (j : Fin n) (i : Fin j.val) (a : A) (l : ℕ) (hl : l < j.val) :
    T l (root j i a) := by
  refine ⟨colN _ _,?_⟩
  intro k h hk
  simp [root,colVal,show h ≠ j by omega]

variable {F : Type} [Field F] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A]

def Prepared (F : Type) [Field F] [Algebra F A] (l : ℕ) (f : G A n → ℂ) (r s : ℕ) :=
  ∃ g : G A n → ℂ, Good F g ∧ (∀ z, Layer r s z → ∀ x, N x → g (z*x) = g x) ∧
    ∀ μ, avg (T l) μ → μ f = μ g

theorem progress (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
    {ν : (A → ℂ) →ₗ[ℂ] ℂ} (hν : plus ν)
    {l : ℕ} {f : G A n → ℂ} (j : Fin n) (hj : l < j.val) (i : Fin j.val)
    (hg : Prepared F l f j.val i.val) : Prepared F l f j.val (i.val+1) := by
  classical
  obtain ⟨g,hg,hi,hm⟩ := hg
  let u := root (A := A) j i
  have hu (a : A) : N (u a) := colN _ _
  have hu' (a b : A) : u (a+b) = u a * u b := rootAdd j i a b
  have eq (a : A) (x : G A n) (hx : N x) : g (u a*x) = g (x*u a) := by
    simpa only [u,inv_mul_cancel_right] using hi _ (comm j i a x hx) _ (mulN hx (hu a))

  let v := fun x => ν (fun a => g (u a*x))
  have vr (x : G A n) (hx : N x) : v x = ν (fun a => g (x*u a)) :=
    congrArg ν (funext fun a => eq a x hx)
  have vl (z : G A n) (hz : N z) (he : ∀ x, N x → g (z*x) = g x) (x : G A n) (hx : N x) :
      v (z*x) = v x := by
    rw [vr _ (mulN hz hx),vr _ hx]
    congr 1; funext a
    rw [mul_assoc,he _ (mulN hx (hu a))]
  refine ⟨v,⟨?_,?_⟩,?_,?_⟩
  · intro k t a
    exact vl _ (colN _ _) (hg.1 k t a)
  · intro k t
    obtain ⟨B,hB,h0,h⟩ := hg.2 k t
    refine ⟨B,hB,h0,?_⟩
    intro x hx a ha
    unfold v
    congr 1; funext b
    rw [← mul_assoc,h _ (mulN (hu b) hx) _ ha]
  · intro z hz x hx
    obtain ⟨a,ha⟩ := peel j i z hz
    have hv := vl _ ha.1 (hi _ ha) _ (mulN (hu a) hx)
    change v (z*(u a)⁻¹*(u a*x)) = v (u a*x) at hv
    rw [← mul_assoc,inv_mul_cancel_right] at hv
    rw [hv]
    simpa only [hu',mul_assoc] using hν.2 a (fun b => g (u b*x))
  · intro μ hμ
    rw [hm _ hμ]
    let H := fun (a : A) (x : G A n) => if N x then g (x*u a) else 0
    have hf : (Set.range H).Finite := by
      apply finRan hc H
      · intro a b
        funext x
        by_cases hx : N x
        · simp only [H,if_pos hx,add_comm a (algebraMap F A b)]
          rw [← eq _ x hx, hu', mul_assoc, hg.1 j i b _ (mulN (hu a) hx),eq _ _ hx]
        · simp [H,hx]
      · obtain ⟨B,hB,h0,h⟩ := hg.2 j i
        refine ⟨B,hB,h0,?_⟩
        intro a b hb
        funext x
        by_cases hx : N x
        · simp only [H,if_pos hx,hu',← mul_assoc]
          exact h _ (mulN hx (hu a)) _ hb
        · simp [H,hx]

    have hz (a : A) : μ (H a) = μ g := by
      rw [← hμ.2.2 _ (rootT j i a l hj) g]
      exact agree hμ (fun x hx => if_pos hx.1)
    symm
    calc
      _ = μ (fun x => ν (fun y => H y x)) := by
        apply agree hμ
        intro x hx
        simp only [vr x hx.1,H,if_pos hx.1]
      _ = ν (fun y => μ (H y)) := exch μ ν H hf
      _ = _ := by simp only [hz, constM hν.1]

theorem unique {p : ℕ} [Fact p.Prime] [CharP A p]
    (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
    {l : ℕ} {f : G A n → ℂ} (hf : Good F f) {μ τ' : (G A n → ℂ) →ₗ[ℂ] ℂ}
    (hμ : avg (T l) μ) (hτ : avg (T l) τ') : μ f = τ' f := by
  obtain ⟨ν,h₁,h₂⟩ := mean p A 1
  have hp : plus (shift ν (fun a => a 0)) :=
    ⟨h₁, fun a g => h₂ (fun _ => a) (fun b => g (b 0))⟩
  have pp (r : ℕ) (hr : l ≤ r) : Prepared F l f r 0 := by
    induction d : n-r generalizing r with
    | zero => exact ⟨f,hf,fun z hz x _ => by rw [topLayer z r (by omega) hz, one_mul],fun _ _ => rfl⟩
    | succ t ih =>
      by_cases h : n ≤ r+1
      · exact ⟨f,hf,fun z hz x _ => by rw [topLayer z r (by omega) hz, one_mul],fun _ _ => rfl⟩
      let j : Fin n := ⟨r+1,by omega⟩
      have hj : j.val = r+1 := rfl
      have pp' (s : ℕ) (hs : s ≤ j.val) : Prepared F l f j.val s := by
        induction s with
        | zero => exact ih (r+1) (by omega) (by omega)
        | succ s ih' => exact progress hc hp j (by omega) ⟨s,hs⟩ (ih' (by omega))
      obtain ⟨g,hg,hi,hm⟩ := pp' _ le_rfl
      exact ⟨g,hg,fun z hz => hi z (endLayer (by omega) z hz),hm⟩
  obtain ⟨g,hg,hi,hm⟩ := pp l le_rfl
  have he (ρ : (G A n → ℂ) →ₗ[ℂ] ℂ) (hρ : avg (T l) ρ) : ρ f = g 1 := by
    rw [hm ρ hρ,← constM hρ.1 (g 1)]
    exact agree hρ fun x hx => by simpa using hi _ hx _ oneN
  rw [he _ hμ,he _ hτ]
end MG