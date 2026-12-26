import Conjectures.TriangleLogSaving.Oh04.Recovery
import Conjectures.TriangleLogSaving.Oe02.Bridge

/-! Relabel a signal by a bijection of finite sets. Complementing a cut
only changes the sign of the linear reading, leaving its square fixed. -/
namespace O4
open Finset OE JG13KPrime

def good (D : Finset ℕ) (w : ℕ → ℝ) :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

def sq (D U : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2

def readOK (H : Finset (Finset ℕ)) :=
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good Q0 w → good Q0 v →
    (∀ U ∈ H.erase E, sq Q0 (cut0 U) w = sq Q0 (cut0 U) v) →
    ∀ i ∈ Q0, w i = v i

namespace Transfer

variable {s t : Finset ℕ} {f : ℕ → ℕ}
noncomputable def put (s : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) (y : ℕ) : ℝ :=
  w (Function.invFunOn f (↑s : Set ℕ) y)

lemma at_image (hf : Set.BijOn f (↑s : Set ℕ) (↑t : Set ℕ)) (w : ℕ → ℝ)
    {x : ℕ} (hx : x ∈ s) : put s f w (f x) = w x := by
  rw [put,hf.injOn.leftInvOn_invFunOn hx]

lemma admissible (hf : Set.BijOn f (↑s : Set ℕ) (↑t : Set ℕ))
    {w : ℕ → ℝ} (hw : good s w) : good t (put s f w) := by
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hf.surjOn hy
    rw [at_image hf w hx]
    exact hw.1 x hx
  refine hw.2.trans (card_le_card_of_injOn f ?_ ?_)
  · intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hf.mapsTo hx,by rwa [at_image hf w hx]⟩
  exact fun _ hx _ hy he => hf.injOn (mem_filter.mp hx).1 (mem_filter.mp hy).1 he

lemma same (hf : Set.BijOn f (↑s : Set ℕ) (↑t : Set ℕ)) (w : ℕ → ℝ)
    {U : Finset ℕ} (hu : U ⊆ s) :
    sq t (U.image f) (put s f w) = sq s U w := by
  unfold sq
  congr 1
  symm
  apply sum_bij (fun x _ => f x)
  · exact fun _ hx => hf.mapsTo hx
  · exact fun _ hx _ hy he => hf.injOn hx hy he
  · intro y hy
    obtain ⟨x,hx,he⟩ := hf.surjOn hy
    exact ⟨x,hx,he⟩
  intro x hx
  have he : f x ∈ U.image f ↔ x ∈ U := by
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := mem_image.mp h
      exact (hf.injOn (hu hy) hx e) ▸ hy
    exact fun h => mem_image_of_mem f h
  simp only [at_image hf w hx,he]

lemma complement (t U : Finset ℕ) (w : ℕ → ℝ) : sq t (t \ U) w = sq t U w := by
  unfold sq
  rw [← neg_sq (∑ x ∈ t, if x ∈ U then -w x else w x),←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro x hx
  by_cases hu : x ∈ U <;> simp [mem_sdiff,hx,hu]

lemma moved (hf : Set.BijOn f (↑s : Set ℕ) (↑t : Set ℕ)) (w : ℕ → ℝ)
    {U V : Finset ℕ} (hu : U ⊆ s) (hv : V = U.image f ∨ V = t \ U.image f) :
    sq t V (put s f w) = sq s U w := by
  rcases hv with rfl|rfl
  · exact same hf w hu
  rw [complement]
  exact same hf w hu

end Transfer

theorem pull {f : ℕ → ℕ} (hf : bij f) {H : Finset (Finset ℕ)} (h : readOK H)
    {norm : Finset ℕ → Finset ℕ} (hs : ∀ U ∈ H, norm U ⊆ D)
    (he : ∀ U ∈ H, cut0 U = (norm U).image f ∨ cut0 U = Q0 \ (norm U).image f)
    (hi : Set.InjOn norm (↑H : Set (Finset ℕ))) :
    OI.Recover (H.image norm) := by
  intro E hE w v hw hv hr i hi'
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hE
  have had : ∀ U ∈ H.erase A,
      sq Q0 (cut0 U) (Transfer.put D f w) = sq Q0 (cut0 U) (Transfer.put D f v) := by
    intro U hU
    obtain ⟨hne,hU⟩ := mem_erase.mp hU
    have hn : norm U ≠ norm A := fun h' => hne (hi hU hA h')
    have hm := hr (norm U) (mem_erase.mpr ⟨hn,mem_image_of_mem norm hU⟩)
    rw [Transfer.moved hf w (hs U hU) (he U hU),Transfer.moved hf v (hs U hU) (he U hU)]
    exact hm
  have eh := h A hA _ _ (Transfer.admissible hf hw) (Transfer.admissible hf hv) had
    (f i) (hf.mapsTo hi')
  rwa [Transfer.at_image hf w hi',Transfer.at_image hf v hi'] at eh

end O4
