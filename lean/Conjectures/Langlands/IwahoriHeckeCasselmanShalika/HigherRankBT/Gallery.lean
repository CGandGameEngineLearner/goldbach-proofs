
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Building
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Descent



namespace LanglandsGroups.HigherRankBT.Building
noncomputable section
open Matrix
open scoped Matrix Pointwise

variable {n : ℕ} {R F : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
  {π : R} (hp : Irreducible π)

open Weyl
variable {A B S T U : Set (Vertex n R F)} {k : ℕ}

/-- Consecutive chambers share all except at most one vertex. Stationary steps
are allowed, so existence of a gallery of length k means distance at most k. -/
def PanelStep {V : Type*} (C D : Set V) : Prop :=
  ∃ x, ∀ y ∈ C, y ≠ x → y ∈ D

theorem PanelStep.image {V : Type*} {C D : Set V} (h : PanelStep C D) (f : V → V) :
    PanelStep (f '' C) (f '' D) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨f x,?_⟩
  rintro _ ⟨y,hy,rfl⟩ he
  exact ⟨y,hx _ hy (fun e => he (congrArg f e)),rfl⟩

def Inside (hp : Irreducible π) (A C : Set (Vertex n R F)) : Prop :=
  C ⊆ A ∧ ∃ g : G n F, C = chamber hp g

inductive Gallery (hp : Irreducible π) (A : Set (Vertex n R F)) :
    Set (Vertex n R F) → Set (Vertex n R F) → ℕ → Prop
  | nil {C} : Inside hp A C → Gallery hp A C C 0
  | snoc {C D E k} : Gallery hp A C D k → PanelStep D E → Inside hp A E →
      Gallery hp A C E (k+1)

theorem Gallery.image {hp : Irreducible π} (h : Gallery hp A S T k)
    (f : Vertex n R F → Vertex n R F)
    (hf : ∀ C, Inside hp A C → Inside hp B (f '' C)) :
    Gallery hp B (f '' S) (f '' T) k := by
  induction h with
  | nil h => exact .nil (hf _ h)
  | snoc _ h h' ih => exact .snoc ih (h.image f) (hf _ h')

theorem Gallery.mono {hp : Irreducible π} (h : Gallery hp A S T k)
    (hab : A ⊆ B) : Gallery hp B S T k := by
  induction h with
  | nil h => exact .nil ⟨h.1.trans hab,h.2⟩
  | snoc _ h h' ih => exact .snoc ih h ⟨h'.1.trans hab,h'.2⟩

theorem Gallery.translate {hp : Irreducible π} (h : Gallery hp Set.univ S T k)
    (a : G n F) : Gallery hp Set.univ ((fun v => a • v) '' S) ((fun v => a • v) '' T) k := by
  apply h.image
  rintro _ ⟨_,g,rfl⟩
  exact ⟨Set.subset_univ _,a*g,(chamber_smul hp a g).symm⟩

/-- Minimum number of panel crossings, with domain A restricting intermediate chambers. -/
def galleryDist (hp : Irreducible π) (A S T : Set (Vertex n R F)) : ℕ :=
  sInf {k : ℕ | Gallery hp A S T k}

theorem simple_cut_fixed {i j : Fin n} (hs : Simple i j) (k : Fin n) (hk : i.val + k.val + 1 ≠ n) :
    transform (Weyl.refl i j) (cut k.val) = (cut k.val : Fin n → ℤ) := by
  funext l
  have hij := hs.ne
  unfold Simple at hs
  rw [transform,back_refl,weight_refl]
  by_cases hli : l = i
  · subst l
    rw [Equiv.swap_apply_left]
    unfold cut
    split_ifs <;> omega
  by_cases hlj : l = j
  · subst l
    rw [Equiv.swap_apply_right]
    unfold cut
    split_ifs <;> omega
  rw [Equiv.swap_apply_of_ne_of_ne hli hlj]
  simp [hli,hlj]

theorem simple_panel {i j : Fin n} (hs : Simple i j) (g : G n F) :
    PanelStep (chamber hp g) (chamber hp (g * mono F hp (Weyl.refl i j))) := by
  refine ⟨coordinates F hp g (cut (n-1-i.val)),?_⟩
  rintro _ ⟨k,rfl⟩ he
  have hk : i.val + k.val + 1 ≠ n := by
    intro h
    have e : n-1-i.val = k.val := by omega
    rw [e] at he
    exact he rfl
  exact ⟨k,by dsimp only; rw [mono_coordinates,simple_cut_fixed hs k hk]⟩

variable [NeZero n]

/-- Zero length preserves the closed alcove, including its vertices. -/
theorem zero_cut (w : Extended n) (hw : length w = 0) (k : Fin n) :
    ∃ (l : Fin n) (z : ℤ), ∀ i, transform w (cut k.val) i = z + cut l.val i := by
  let y := transform w (cut k.val)
  have H (i j : Fin n) (h : i ≤ j) : y i ≤ y j ∧ y j ≤ y i + 1 := by
    have he := (length_zero w).mp hw i j
    simp only [offset,ite_eq_right h.not_gt,add_zero] at he
    simp only [y,transform,cut]
    split_ifs at he ⊢ <;> omega
  let x := fun i => y i - y 0
  have hx : Monotone x := fun _ _ h => sub_le_sub (H _ _ h).1 le_rfl
  have hr (i) : 0 ≤ x i ∧ x i ≤ 1 := by
    have := H 0 i (Fin.zero_le i)
    unfold x
    omega
  have hz : ¬ (fun _ => (1 : ℤ)) ≤ x := by
    intro h
    have : 1 ≤ y 0 - y 0 := h 0
    omega
  obtain ⟨l,hl⟩ := monotone_cut x hx hr hz
  refine ⟨l,y 0,fun i => ?_⟩
  rw [hl]
  change y i = y 0 + (y i - y 0)
  omega

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem zero_chamber (w : Extended n) (hw : length w = 0) (g : G n F) :
    chamber hp (g * mono F hp w) = chamber hp g := by
  apply Set.eq_of_subset_of_ncard_le _ (by rw [chamber_card,chamber_card]) (chamber_finite hp g)
  rintro _ ⟨k,rfl⟩
  obtain ⟨l,z,hz⟩ := zero_cut w hw k
  exact ⟨l,by dsimp only; rw [mono_coordinates,funext hz,coordinates_shift]⟩

theorem weyl_gallery (w : Extended n) (g : G n F) :
    Gallery hp (apartment hp g) (chamber hp g) (chamber hp (g * mono F hp w)) (length w) := by
  induction w using length_induction_right with
  | base w hw =>
    rw [zero_chamber hp w hw,hw]
    exact .nil ⟨chamber_subset hp g,g,rfl⟩
  | @step i j hs w hw ih =>
    rw [hs.ascend_right w hw,map_mul,← mul_assoc]
    refine .snoc ih (simple_panel hp hs _) ⟨?_,_,rfl⟩
    have h := chamber_subset hp (g * mono F hp w * mono F hp (Weyl.refl i j))
    rwa [mono_apartment,mono_apartment] at h

theorem gallery_connected (g h : G n F) :
    ∃ k, Gallery hp Set.univ (chamber hp g) (chamber hp h) k := by
  obtain ⟨w,u,v,hu,hv,e⟩ := bruhat_exists hp (g⁻¹ * h)
  have he : h = g * u * mono F hp w * v := by
    rw [mul_assoc g,mul_assoc g,← e,mul_inv_cancel_left]
  have H := (weyl_gallery hp w (g*u)).mono (Set.subset_univ _)
  rw [iw_chamber hp hu g] at H
  exact ⟨length w,by rw [he,iw_chamber hp hv]; exact H⟩

theorem retract_center :
    retract hp '' chamber hp (1 : G n F) = chamber hp (1 : G n F) := by
  have h x (hx : x ∈ chamber hp (1 : G n F)) : retract hp x = x :=
    retract_fixed hp (chamber_subset hp _ hx)
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [h _ hy]
  · intro hx
    exact ⟨x,hx,h _ hx⟩

theorem Gallery.retract {hp : Irreducible π} (h : Gallery hp Set.univ S T k) :
    Gallery hp (apartment hp (1 : G n F)) (retract hp '' S) (retract hp '' T) k := by
  apply h.image
  rintro _ ⟨_,g,rfl⟩
  obtain ⟨_,_,w,hw,_⟩ := retract_chamber hp g
  exact ⟨(retract_simplicial hp (chamber_simplex hp g)).2,LanglandsGroups.HigherRankBT.mono F hp w,hw⟩

/-- Exact equality of all gallery radius predicates. The backward direction
translates a gallery inside the apartment by a single element of I. -/
theorem gallery_iff_retract (g : G n F) (r : ℕ) :
    Gallery hp Set.univ (chamber hp (1 : G n F)) (chamber hp g) r ↔
    Gallery hp (apartment hp (1 : G n F)) (chamber hp 1) (retract hp '' chamber hp g) r := by
  constructor
  · intro h
    have h' := h.retract
    rwa [retract_center] at h'
  · intro h
    obtain ⟨u,hu,w,hw,he⟩ := retract_chamber hp g
    have hh := (h.mono (Set.subset_univ _)).translate u
    rw [hw,← he,← chamber_smul,mul_one] at hh
    have hu' := iw_chamber hp hu (1 : G n F)
    rw [one_mul] at hu'
    rwa [hu'] at hh

theorem gallery_distance_retract (g : G n F) :
    galleryDist hp Set.univ (chamber hp (1 : G n F)) (chamber hp g) =
    galleryDist hp (apartment hp (1 : G n F)) (chamber hp 1) (retract hp '' chamber hp g) := by
  unfold galleryDist
  simp_rw [gallery_iff_retract hp g]

theorem gallery_distance_attained (g h : G n F) :
    Gallery hp Set.univ (chamber hp g) (chamber hp h)
      (galleryDist hp Set.univ (chamber hp g) (chamber hp h)) :=
  Nat.sInf_mem (show {k | Gallery hp Set.univ (chamber hp g) (chamber hp h) k}.Nonempty
    from gallery_connected hp g h)

end
end LanglandsGroups.HigherRankBT.Building

