import Conjectures.Bsd.ClosureP03TowerExistence

/-!
Adapted from OpenAI math (Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2):
OAI/NumberTheory/BSD/RADCOM/EC/Jet/{Kernel,DivLES}.lean.
Cohomological inputs and Cartier cutting decomposition for jet kernels.
-/

noncomputable section

namespace Conjectures.Bsd.C05Coupling.Kernel

open CategoryTheory Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.SeedEcTower.AG.Space

/-- Cohomological inputs. -/
class DivLES : Prop where
  div {A : Type} [CommRing A] {X : Space A} [X.Admissible] {L M : Line X} {u x : X.Fn}
    (hu : u ∈ L.sects) (h : X.Cartier u) (hx : x ∈ M.sects)
    (hz : (L.V hu).ι.comap x = 0) :
    ∃ y ∈ (M - L).sects, x = u * y
  cut {A : Type} [CommRing A] {X : Space A} [X.Admissible] {L M : Line X} {u : X.Fn}
    (hu : u ∈ L.sects) (h : X.Cartier u) (hac : M.Acyclic) (hac' : (M - L).Acyclic) :
    (L.V hu).space.Admissible ∧ (M.pull (L.V hu).ι).Acyclic ∧
    ∀ y ∈ (M.pull (L.V hu).ι).sects, ∃ z ∈ M.sects, (L.V hu).ι.comap z = y
  bpf {A : Type} [CommRing A] {X : Space A} [X.Admissible]
    {L M N : Line X} {u v x : X.Fn}
    (hu : u ∈ L.sects) (hv : v ∈ M.sects) (h : Bpf u v)
    (hac : (N - L - M).Acyclic) (hx : x ∈ N.sects) :
    ∃ a ∈ (N - L).sects, ∃ b ∈ (N - M).sects, x = u * a + v * b

private lemma split_koszul {R : Type*} [CommRing R] {u v : R} (h : IsCoprime u v) :
    let f : Matrix (Fin 2) Unit R := .of fun i _ => ![-v, u] i
    let g : Matrix Unit (Fin 2) R := .of fun _ i => ![u, v] i
    Mat.Split f g := by
  obtain ⟨a, b, e⟩ := h
  dsimp
  apply Mat.Split.of_card
  · ext
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · refine ⟨.of fun _ i => ![-b, a] i, ?_⟩
    ext
    simpa [Matrix.mul_apply, Fin.sum_univ_two, add_comm] using e
  · refine ⟨.of fun i _ => ![a, b] i, ?_⟩
    ext
    simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using e
  · simp

private lemma lift_pair
    {A : Type} [CommRing A] {X : Space A} [X.Admissible]
    {L M N : Line X} {u v x : X.Fn}
    (hu : u ∈ L.sects) (hv : v ∈ M.sects) (h : Bpf u v)
    (hac : (N - L - M).Acyclic) (hx : x ∈ N.sects) :
    ∃ a ∈ (N - L).sects, ∃ b ∈ (N - M).sects, x = u * a + v * b := by
  let P := Bundle.lines ![N - L, N - M]
  let f : Matrix (Fin 2) Unit X.Fn := .of fun i _ => ![-v, u] i
  let g : Matrix Unit (Fin 2) X.Fn := .of fun _ i => ![u, v] i
  have hf : f ∈ (N - L - M).bundle.hom P := by
    refine Bundle.mem_lines_right.mpr fun i => ?_
    rw [Line.mem_bundle_hom]
    fin_cases i
    · change -v ∈ (N - L - (N - L - M)).sects
      rw [sub_sub_cancel]
      exact neg_mem hv
    · change u ∈ (N - M - (N - L - M)).sects
      rwa [show N - M - (N - L - M) = L by abel]
  have hg : g ∈ P.hom N.bundle := by
    refine Bundle.mem_lines_left.mpr fun i => ?_
    rw [Line.mem_bundle_hom]
    fin_cases i
    · change u ∈ (N - (N - L)).sects
      rwa [sub_sub_cancel]
    · change v ∈ (N - (N - M)).sects
      rwa [sub_sub_cancel]
  let x' : N.bundle.sects := ⟨.of fun _ _ => x, N.mem_bundle_sects.mpr hx⟩
  have hles := Bundle.les hf hg (split_koszul h.isCoprime)
  obtain ⟨z, hz⟩ := (hles.exact_c 0 (N.bundle.toH0 x')).mp ((hac 1 (by decide)).elim _ _)
  obtain ⟨y, rfl⟩ := P.toH0_bijective.2 z
  rw [Bundle.Hmap_toH0] at hz
  have hy := Bundle.mem_sects_lines.mp y.property
  refine ⟨y.val 0 (), hy 0, y.val 1 (), hy 1, ?_⟩
  have e : x = (g * y.val) () () :=
    congrArg (fun s : N.bundle.sects => s.val () ()) (N.bundle.toH0_bijective.1 hz).symm
  rw [e, Matrix.mul_apply, Fin.sum_univ_two]
  rfl

theorem divLES : DivLES where
  div {A} _ {X} _ {L M} {u x} hu h hx hz := by
    have hm : u ∈ (M - (M - L)).sects := by rwa [sub_sub_cancel]
    obtain ⟨z, e⟩ := (Line.exact_divisor hm (h.divisor hu) ⟨x, hx⟩).mp (Subtype.ext hz)
    exact ⟨z.val, z.property, congrArg Subtype.val e.symm⟩
  cut {A} _ {X} _ {L M} {u} hu h hac hac' := by
    have hm : u ∈ (M - (M - L)).sects := by rwa [sub_sub_cancel]
    have hd := h.divisor hu
    refine ⟨(hd.chartAffine hu).admissible, ?_, ?_⟩
    · have hles := Line.les hm hd
      intro n hn
      have hsurj : Function.Surjective (M.Hpull (L.V hu).ι n) :=
        fun y => (hles.exact_c n y).mp ((hac' _ n.succ_ne_zero).elim _ _)
      have := hac n hn
      exact hsurj.subsingleton
    · intro y hy
      obtain ⟨z, hz⟩ := Line.Γpull_surjective_of_divisor hm hd (hac' _ (by decide)) ⟨y, hy⟩
      exact ⟨z.val, z.property, congrArg Subtype.val hz⟩
  bpf := lift_pair

variable {A : Type} [CommRing A] {X Y : Space A} {I : Type} {u : I → X.Fn}

/-- Cartier lifting relative to already killed walls. -/
def CanCut (u : I → X.Fn) (t : Finset I) (i : I) : Prop :=
  ∀ ⦃R : LR A⦄ (x : X R), (∀ j ∈ t, u j x = 0) →
    ∃ (S : LR A) (y : X S) (f : S →ₐ[A] R),
      IsLocalHom f ∧ X.mapOne f y = x ∧ (∀ j ∈ t, u j y = 0) ∧ IsRegular (u i y)

/-- Cartier cutting in any order of equal-priority indices, increasing priority. -/
def Cuts (u : I → X.Fn) (s : Finset I) (p : I → ℕ := fun _ => 0) : Prop :=
  ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → (∀ j ∈ t, p j ≤ p i) →
    (∀ j ∈ s, p j < p i → j ∈ t) → CanCut u t i

variable {s : Finset I} {p : I → ℕ} {i : I}

theorem CanCut.cartier (h : CanCut u ∅ i) : X.Cartier (u i) := by
  intro R x
  obtain ⟨S, y, f, hf, e, -, hr⟩ := h x (by simp)
  exact ⟨S, y, f, hf, e, hr⟩

theorem Cuts.first (hc : Cuts u s p) (hi : i ∈ s) (hmin : ∀ j ∈ s, p i ≤ p j) :
    X.Cartier (u i) :=
  (hc i hi ∅ (by simp) (by simp) (by simp)
    (fun j hj h => (h.not_ge (hmin j hj)).elim)).cartier

theorem Cuts.after [DecidableEq I] (hc : Cuts u s p) (hi : i ∈ s) (hmin : ∀ j ∈ s, p i ≤ p j)
    {L : Line X} (hu : u i ∈ L.sects) :
    Cuts (fun j => (L.V hu).ι.comap (u j)) (s.erase i) p := by
  intro j hj t ht hjt he hg R x hx
  obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
  have hjc : CanCut u (insert i t) j := by
    apply hc j hj
    · exact Finset.insert_subset hi (ht.trans (Finset.erase_subset ..))
    · simp [hne, hjt]
    · exact (Finset.forall_mem_insert _ _ _).mpr ⟨hmin _ hj, he⟩
    · intro k hk hk'
      by_cases e : k = i
      · simp [e]
      exact Finset.mem_insert_of_mem (hg k (Finset.mem_erase.mpr ⟨e, hk⟩) hk')
  obtain ⟨S, y, f, hf, e, hy, hr⟩ :=
    hjc x.val ((Finset.forall_mem_insert _ _ _).mpr ⟨x.property, hx⟩)
  obtain ⟨hi', ht'⟩ := (Finset.forall_mem_insert _ _ _).mp hy
  exact ⟨S, ⟨y, hi'⟩, f, hf, Subtype.ext e, ht', hr⟩

theorem Cuts.retract (hc : Cuts u s p) (f : Y ⟶ X) (g : X ⟶ Y) (hf : f ≫ g = 𝟙 Y)
    (hu : ∀ j ∈ s, (g ≫ f).comap (u j) = u j) :
    Cuts (fun j => f.comap (u j)) s p := by
  intro i hi t ht hit he hg R y hy
  obtain ⟨S, x, k, hk, e, hx, hr⟩ := hc i hi t ht hit he hg (f y) hy
  have hu' (j) (hj : j ∈ s) :
      f.comap (u j) (g x) = u j x := congrArg (fun v : X.Fn => v x) (hu j hj)
  refine ⟨S, g x, k, hk, ?_, fun j hj => (hu' j (ht hj)).trans (hx j hj), ?_⟩
  · rw [← Hom.natural_one, e, ← Space.comp_apply, hf, Space.id_apply]
  · change IsRegular (f.comap (u i) (g x))
    rwa [hu' i hi]

variable [DivLES]

theorem Cuts.decompose [X.Admissible] (hc : Cuts u s p)
    {L : I → Line X} {M : Line X}
    (hu : ∀ j ∈ s, u j ∈ (L j).sects)
    (hac : ∀ t ⊆ s, (M - ∑ j ∈ t, L j).Acyclic)
    {x : X.Fn} (hx : x ∈ M.sects)
    (hz : ∀ ⦃R⦄ (P : X R), (∀ j ∈ s, u j P = 0) → x P = 0) :
    ∃ g : I → X.Fn, (∀ j ∈ s, g j ∈ (M - L j).sects) ∧ x = ∑ j ∈ s, u j * g j := by
  classical
  induction s using Finset.strongInductionOn generalizing X with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ => 0, by simp, ?_⟩
      rw [Finset.sum_empty]
      apply Fn.ext
      intro R P
      exact hz P (by simp)
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image p hne
    let t := s.erase i
    have ht : t ⊂ s := Finset.erase_ssubset hi
    have hit : i ∉ t := Finset.notMem_erase _ _
    have hv := hu i hi
    have hci := hc.first hi hmin
    let f := ((L i).V hv).ι
    have cut (q : Finset I) (hqt : q ⊆ t) :=
      DivLES.cut hv hci (hac q (hqt.trans ht.1)) (by
        have := hac (insert i q) (Finset.insert_subset hi (hqt.trans ht.1))
        rw [Finset.sum_insert (fun h => hit (hqt h)), add_comm, ← sub_sub] at this
        exact this)
    have := (cut ∅ (by simp)).1
    have hac' (q : Finset I) (hqt : q ⊆ t) :
        (M.pull f - ∑ j ∈ q, (L j).pull f).Acyclic := by
      have he : (∑ j ∈ q, L j).pull f = ∑ j ∈ q, (L j).pull f :=
        map_sum (Line.pullAdd f) _ _
      rw [← he]
      exact (cut q hqt).2.1
    obtain ⟨g', hg', e'⟩ := ih t ht (hc.after hi hmin hv) (L := fun j => (L j).pull f)
      (fun j hj => Line.comap_mem _ f (hu j (ht.1 hj))) hac' (M.comap_mem f hx) (by
        intro R P hP
        apply hz (f P)
        intro j hj
        by_cases e : j = i
        · subst j; exact P.property
        exact hP j (Finset.mem_erase.mpr ⟨e, hj⟩))
    have lift (j : I) (hj : j ∈ t) :
        ∃ z ∈ (M - L j).sects, f.comap z = g' j := by
      have h := (cut {j} (by simpa)).2.2
      rw [Finset.sum_singleton] at h
      exact h (g' j) (hg' j hj)
    choose! g hg e using lift
    have hx' : x - ∑ j ∈ t, u j * g j ∈ M.sects := by
      refine sub_mem hx (sum_mem fun j hj => ?_)
      simpa using Line.mul_mem (hu _ (ht.1 hj)) (hg j hj)
    obtain ⟨a, ha, ea⟩ := DivLES.div hv hci hx' (by
      change f.comap _ = _
      rw [map_sub, sub_eq_zero, e', map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, e j hj])
    rw [← Finset.insert_erase hi]
    simp only [Finset.forall_mem_insert]
    refine ⟨Function.update g i a, ⟨by simpa, ?_⟩, ?_⟩
    · intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      exact hg j hj
    · rw [Finset.sum_insert hit, Function.update_self]
      refine (sub_eq_iff_eq_add.mp ea).trans (congrArg _ (Finset.sum_congr rfl ?_))
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

variable {L M N : Line X}

/-- Strict line invariance implies section invariance. -/
def Fixes (r : X ⟶ X) : Prop :=
  ∀ ⦃L : Line X⦄, L.pull r = L → ∀ ⦃x⦄, x ∈ L.sects → r.comap x = x

private theorem comap_back {f : Y ⟶ X} {g : X ⟶ Y} (hL : L.pull (g ≫ f) = L)
    (hM : M.pull (g ≫ f) = M)
    {y} (hy : y ∈ (M.pull f - L.pull f).sects) :
    g.comap y ∈ (M - L).sects := by
  have h : g.comap y ∈ (M.pull (g ≫ f) - L.pull (g ≫ f)).sects :=
    Line.comap_mem _ g hy
  rwa [hM, hL] at h

private theorem Fixes.two {f : Y ⟶ X} {g : X ⟶ Y}
    (h : Fixes (g ≫ f)) (hL : L.pull (g ≫ f) = L) {x} (hx : x ∈ L.sects) :
    g.comap (f.comap x) = x := h hL hx

variable [Y.Admissible]

theorem Cuts.decompose_via (hc : Cuts u s p)
    (f : Y ⟶ X) (g : X ⟶ Y) (fg : f ≫ g = 𝟙 Y)
    (hfix : Fixes (g ≫ f)) {L : I → Line X}
    (hM : M.pull (g ≫ f) = M) (hL : ∀ j ∈ s, (L j).pull (g ≫ f) = L j)
    (hu : ∀ j ∈ s, u j ∈ (L j).sects)
    (hac : ∀ t ⊆ s, ((M - ∑ j ∈ t, L j).pull f).Acyclic)
    {x : X.Fn} (hx : x ∈ M.sects)
    (hz : ∀ ⦃R⦄ (P : X R), (∀ j ∈ s, u j P = 0) → x P = 0) :
    ∃ z : I → X.Fn, (∀ j ∈ s, z j ∈ (M - L j).sects) ∧ x = ∑ j ∈ s, u j * z j := by
  have hc' := hc.retract f g fg (fun j hj => hfix (hL j hj) (hu j hj))
  have hac' : ∀ t ⊆ s, (M.pull f - ∑ j ∈ t, (L j).pull f).Acyclic := by
    intro t ht
    have he : (∑ j ∈ t, L j).pull f = ∑ j ∈ t, (L j).pull f :=
      map_sum (Line.pullAdd f) _ _
    rw [← he]
    exact hac t ht
  obtain ⟨z, hz', e⟩ := hc'.decompose (L := fun j => (L j).pull f)
    (fun j hj => Line.comap_mem _ f (hu j hj)) hac' (M.comap_mem f hx) (fun _ P => hz (f P))
  refine ⟨fun j => g.comap (z j), fun j hj => comap_back (hL j hj) hM (hz' j hj), ?_⟩
  rw [← hfix.two hM hx, e, map_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [map_mul, hfix.two (hL j hj) (hu j hj)]

theorem bpf_via (f : Y ⟶ X) (g : X ⟶ Y) (hfix : Fixes (g ≫ f))
    (hL : L.pull (g ≫ f) = L) (hM : M.pull (g ≫ f) = M) (hN : N.pull (g ≫ f) = N)
    (hac : ((N - L - M).pull f).Acyclic)
    {u v x : X.Fn} (hu : u ∈ L.sects) (hv : v ∈ M.sects)
    (hb : Bpf u v) (hx : x ∈ N.sects) :
    ∃ a ∈ (N - L).sects, ∃ b ∈ (N - M).sects, x = u * a + v * b := by
  obtain ⟨a, ha, b, hb, e⟩ := DivLES.bpf (N := N.pull f)
    (L.comap_mem f hu) (M.comap_mem f hv) (fun _ P => hb (f P)) hac (N.comap_mem f hx)
  refine ⟨_, comap_back hL hN ha, _, comap_back hM hN hb, ?_⟩
  rw [← hfix.two hN hx, e, map_add, map_mul, map_mul, hfix.two hL hu, hfix.two hM hv]

end Conjectures.Bsd.C05Coupling.Kernel
