import Conjectures.TriangleLogSaving.Oz02.Minor
import Conjectures.TriangleLogSaving.Oz02.Graph

namespace OZFinite
open Finset

def pivot (x : ℕ) (v w : ℕ → ℤ) (i : ℕ) : ℤ := v x * w i - w x * v i

def echelon (s : Bool) (F : List ℕ) : List ℕ → List (ℕ → ℤ) → Bool
  | _, [] => false
  | [], v::_ => !s || (List.range 187).all (fun i => F.contains i || (v i != 0))
  | x::G, v::W => v x != 0 && echelon s F G (W.map (pivot x v))

def annul (v : ℕ → ℤ) (z : ℕ → ℝ) : Prop :=
  ∑ i ∈ range 187, (v i : ℝ) * z i = 0

private theorem pivot_eq (x : ℕ) (v w : ℕ → ℤ) (z : ℕ → ℝ) (hv : annul v z)
    (hw : annul w z) : annul (pivot x v w) (fun i => if i = x then 0 else z i) := by
  unfold annul at *
  calc
    _ = ∑ i ∈ range 187, (pivot x v w i : ℝ) * z i := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i = x
      · subst i
        simp [pivot,mul_comm]
      · simp [h]
    _ = 0 := by
      simp only [pivot, Int.cast_sub, Int.cast_mul, sub_mul, mul_assoc, sum_sub_distrib,
        ← mul_sum, hw, hv, mul_zero, sub_zero]

private theorem last (v : ℕ → ℤ) (z : ℕ → ℝ) (hv : annul v z)
    (i : ℕ) (hi : i < 187) (hz : ∀ j < 187, j ≠ i → z j = 0) (hne : v i ≠ 0) :
    z i = 0 := by
  unfold annul at hv
  rw [sum_eq_single_of_mem i (mem_range.mpr hi) (fun j hj hji => by
      rw [hz j (mem_range.mp hj) hji,mul_zero])] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by exact_mod_cast hne)

theorem echelon_sound (s : Bool) (F : List ℕ) (e : ℕ)
    (G : List ℕ) (V : List (ℕ → ℤ)) (ht : echelon s F G V = true)
    (z : ℕ → ℝ) (hs : ∀ i < 187, z i ≠ 0 → i ∈ G ∨ s = true ∧ i ∉ F ∧ i = e)
    (hz : ∀ v ∈ V, annul v z) : ∀ i < 187, z i = 0 := by
  induction G generalizing V z with
  | nil =>
    cases V with
    | nil => simp [echelon] at ht
    | cons v W =>
      simp only [List.not_mem_nil, false_or] at hs
      intro i hi
      by_contra hn
      obtain ⟨h₁,h₂,h₃⟩ := hs i hi hn
      simp only [echelon, h₁, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, List.contains_iff_mem, bne_iff_ne] at ht
      apply hn
      apply last v z (hz v (by simp)) i hi _ ((ht i hi).resolve_left h₂)
      intro j hj hji
      by_contra hn'
      exact hji ((hs j hj hn').2.2.trans h₃.symm)
  | cons x G ih =>
    cases V with
    | nil => simp [echelon] at ht
    | cons v W =>
      rw [echelon,Bool.and_eq_true,bne_iff_ne] at ht
      let z' (j : ℕ) := if j = x then (0 : ℝ) else z j
      have hv := hz v (by simp)
      have hs' (i : ℕ) (hi : i < 187) (hn : z' i ≠ 0) :
          i ∈ G ∨ s = true ∧ i ∉ F ∧ i = e := by
        have hix : i ≠ x := by intro h; simp [z',h] at hn
        rw [show z' i = z i from ite_eq_right hix] at hn
        simpa only [List.mem_cons, hix, false_or] using hs i hi hn
      have hz' : ∀ u ∈ W.map (pivot x v), annul u z' := by
        intro u hu
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
        exact pivot_eq x v w z hv (hz w (List.mem_cons_of_mem _ hw))
      have hout (j : ℕ) (hj : j < 187) (hjx : j ≠ x) : z j = 0 := by
        simpa only [z',ite_eq_right hjx] using ih _ ht.2 z' hs' hz' j hj
      intro i hi
      by_cases h : i = x
      · subst i
        exact last v z hv x hi hout ht.1
      · exact hout i hi h

def largeTest (P : ℕ → ℕ) (s : Bool) : Bool :=
  big.all fun F => echelon s F F ((List.range 6).map (ouK P))

theorem large_sound (P : ℕ → ℕ) (s : Bool) (h : largeTest P s = true)
    (F : List ℕ) (hF : F ∈ big) (e : ℕ) (he : s = true ∨ e = 187)
    (z : ℕ → ℝ) (hs : ∀ i < 187, i ∉ F → i ≠ e → z i = 0)
    (hz : ∀ r < 6, ∑ i ∈ range 187, (ouK P r i : ℝ) * z i = 0) :
    ∀ i < 187, z i = 0 := by
  apply echelon_sound s F e F _ (List.all_eq_true.mp h F hF) z
  · intro i hi hn
    by_cases hf : i ∈ F
    · exact .inl hf
    have he' : i = e := Classical.byContradiction fun hne => hn (hs i hi hf hne)
    exact .inr ⟨he.resolve_right (by omega),hf,he'⟩
  · intro v hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    exact hz r (List.mem_range.mp hr)

end OZFinite
