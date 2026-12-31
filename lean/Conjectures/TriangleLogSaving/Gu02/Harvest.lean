import Conjectures.TriangleLogSaving.Gu02.Choose
import Conjectures.TriangleLogSaving.Gu02.Raw
import Conjectures.TriangleLogSaving.Gu02.PairC
import Conjectures.TriangleLogSaving.Gu02.Fit
import Conjectures.TriangleLogSaving.Gu02.Prices
import Conjectures.TriangleLogSaving.Gu02.Masks

open Finset Filter
open scoped Classical
noncomputable section
namespace ShiftR

-- The six-root pool can serve either sign. Four-root and five-root pools
-- are used separately so that the sieve has slack at every selection.
theorem harvest (k h n m d e b : ℕ) (w : Stage k h n m d e b) (l t : ℝ)
    (g : FieldG k h n l t) (f : ℕ) (he : e = 8*f) :
    ∃ P Q Z U X : Finset ℕ, (∀ x ∈ X, sw n m b l x) ∧
      (∀ x ∈ A m b P Q Z U, goodA n l x) ∧
      P.card = 3*f ∧ Q.card = 3*f ∧ Z.card = d ∧ U.card+6*f+d = 8*f*h ∧ X.card = 2*f*h ∧
      batch m P Q Z U X ∧ bal d e P Q ∧ asym X := by
  let R := smallF n l (root4 n m b)
  let S := smallF n l (root6 n m b)
  let Z₀ := smallF n l (root5 n m b)
  let U₀ := smallF n l {(n:ℤ)}
  obtain ⟨⟨hr,hr'⟩,⟨hs,hs'⟩,⟨hz,hz'⟩,hu,hu'⟩ := raw k h n m d e b l t w g
  have ht : 1 ≤ t := by linarith only [g.high]
  have ht' : 0 < t := by linarith only [ht]
  have hm : n = h*m := w.nH.trans (mul_comm _ _)
  have hp : ((repeats R m).card:ℝ)*t^191 ≤ (h:ℝ)*n :=
    pairC n m h _ 8 l t w.mpos hm ht g.hi (by decide) (by decide)
      (masks k h n m d e b w 4 (Or.inl rfl))
  have hq : ((repeats S m).card:ℝ)*t^263 ≤ (h:ℝ)*n :=
    pairC n m h _ 11 l t w.mpos hm ht g.hi (by decide) (by decide)
      (masks k h n m d e b w 6 (Or.inr rfl))
  have hc : ((repeats S e).card:ℝ)*t^263 ≤ ((h^3:ℕ):ℝ)*n :=
    pairC n e (h^3) _ 11 l t w.em w.ne' ht g.hi (by decide) (by decide)
      (masks k h n m d e b w 6 (Or.inr rfl))
  have hl (D : Finset ℤ) (x : ℕ) (hx : x ∈ smallF n l D) : x < n := by
    have := (mem_Icc.mp (mem_filter.mp hx).1).2
    have := w.npos
    omega
  let cnt := fun W : Finset ℕ => (W.image fun x => x % m).card
  obtain ⟨r1,s1,z1,u1,c1⟩ := prices k h n m d e b l t w g (cnt R) (cnt S) (cnt Z₀) (cnt U₀)
    _ _ _
    (hr.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast keep R m) (by positivity)))
    (hs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast keep S m) (by positivity)))
    (hz.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast plain Z₀ n m h w.mp w.nH (hl _)) (by positivity)))
    (hu.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast plain U₀ n m h w.mp w.nH (hl _)) (by positivity)))
    hp hq hc
  have hmem : ∀ x ∈ R ∪ S ∪ Z₀, sw n m b l x := by
    intro x hx
    rcases mem_union.mp hx with h1|h1
    · rcases mem_union.mp h1 with h2|h2
      · exact hr' _ h2
      · exact (hs' _ h2).1
    · exact (hz' _ h1).1
  obtain ⟨P,Q,Z,U,X,hP,hQ,hZ,hU,hX,p,q,z,u,x,ha,hf,hx⟩ :=
    chooseAll k h n m d e b w f he R S Z₀ U₀ (fun _ hy => (hmem _ hy).1.1) r1 s1 z1 u1
      (fun W hw hh => fewBound k h n m d e b w _ _ c1 (few S W h d e w.dp hw hh))
  refine ⟨P,Q,Z,U,X,fun _ hy => hmem _ (hX hy),?_,p,q,z,u,x,ha,hf,hx⟩
  intro v hv
  simp only [A,leftS,rightS,onS,mem_union,mem_image] at hv
  rcases hv with ((⟨a,h,rfl⟩|⟨a,h,rfl⟩)|⟨a,h,rfl⟩)|h
  · exact (hs' _ (hP h)).2.1
  · exact (hs' _ (hQ h)).2.2
  · exact (hz' _ (hZ h)).2
  · exact hu' _ (hU h)
end ShiftR
