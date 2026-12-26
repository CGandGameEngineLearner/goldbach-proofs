import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Incidence

/-!
For the separated-degree case we keep one full set of s incidences at each
right vertex, and also a pair. All remaining incidences can be paired globally.
This suffices for the required lower bound on the sum of the colors.
-/
namespace BAM.Far
open Finset

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {s t : ℕ}

abbrev Picks (Y : Type) (s : ℕ) := Y × (Fin s ⊕ Bool)
abbrev Halves (E Y : Type) (s : ℕ) := E ⊕ (Y × Fin s)
abbrev Links (Y : Type) (s k : ℕ) := (Y × Fin s) ⊕ Y ⊕ Fin k

omit [Fintype X] [Fintype Y] [DecidableEq E] in
lemma choose_picks (B : Board X Y E s t) (ht : s + 2 ≤ t) :
    ∃ P : Picks Y s → E, Function.Injective P ∧ ∀ z, B.R (P z) = z.1 := by
  have hh (y) : Nonempty ((Fin s ⊕ Bool) ↪ ↥(univ.filter (fun e => B.R e = y))) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe, B.right_deg]
    exact ht
  let K := fun y => (hh y).some
  let P := fun z : Picks Y s => (K z.1 z.2).val
  have hp : ∀ z, B.R (P z) = z.1 := fun z => (mem_filter.mp (K z.1 z.2).property).2
  refine ⟨P, ?_, hp⟩
  rintro ⟨y,i⟩ ⟨z,j⟩ he
  have hy : y = z := (hp _).symm.trans ((congrArg B.R he).trans (hp _))
  subst z
  have hij : i = j := (K y).injective (Subtype.ext he)
  rw [hij]

lemma unused_pairing (B : Board X Y E s t) (he : Even s)
    (P : Picks Y s → E) (hi : Function.Injective P) :
    ∃ k, Nonempty ((Fin k × Bool) ≃ ↥(univ.image P)ᶜ) := by
  let U := (univ.image P)ᶜ
  have hsum : Fintype.card U + Fintype.card Y * (s+2) = Fintype.card E := by
    have hpart := card_union_add_card_inter ((univ.image P)ᶜ) (univ.image P)
    rw [show (univ.image P)ᶜ ∪ univ.image P = univ by simp,
      show (univ.image P)ᶜ ∩ univ.image P = ∅ by simp, card_univ, card_empty,
      Nat.add_zero, card_image_of_injective _ hi, card_univ] at hpart
    unfold Picks at hpart
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at hpart
    rw [Fintype.card_coe]
    exact hpart.symm
  have h0 : Even (Fintype.card E) := B.card_left.symm ▸ he.mul_left _
  have h1 : Even (Fintype.card Y * (s+2)) := (he.add (by decide : Even 2)).mul_left _
  obtain ⟨k, hk⟩ : Even (Fintype.card U) := by
    rw [show Fintype.card U = Fintype.card E - Fintype.card Y * (s+2) by omega]
    obtain ⟨i, hi⟩ := h0
    obtain ⟨j, hj⟩ := h1
    exact ⟨i-j, by omega⟩
  refine ⟨k, ⟨Fintype.equivOfCardEq ?_⟩⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_two]
  exact hk.symm

variable {k : ℕ}

def pack (P : Picks Y s → E) (L : (Fin k × Bool) ≃ ↥(univ.image P)ᶜ) :
    Links Y s k × Bool → Halves E Y s
  | (.inl (y,i), false) => .inl (P (y,.inl i))
  | (.inl z, true) => .inr z
  | (.inr (.inl y), b) => .inl (P (y,.inr b))
  | (.inr (.inr j), b) => .inl (L (j,b)).val

omit [DecidableEq Y] in
lemma pack_bijective (P : Picks Y s → E) (hi : Function.Injective P)
    (L : (Fin k × Bool) ≃ ↥(univ.image P)ᶜ) :
    Function.Bijective (pack P L) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · rintro (e | z)
    · by_cases h : e ∈ univ.image P
      · obtain ⟨⟨y,i | b⟩, -, rfl⟩ := mem_image.mp h
        · exact ⟨(.inl (y,i),false), rfl⟩
        · exact ⟨(.inr (.inl y), b), rfl⟩
      · obtain ⟨⟨j,b⟩, he⟩ := L.surjective ⟨e, mem_compl.mpr h⟩
        exact ⟨(.inr (.inr j), b), congrArg Sum.inl (congrArg Subtype.val he)⟩
    · exact ⟨(.inl z, true), rfl⟩
  · have hpart := card_union_add_card_inter ((univ.image P)ᶜ) (univ.image P)
    rw [show (univ.image P)ᶜ ∪ univ.image P = univ by simp,
      show (univ.image P)ᶜ ∩ univ.image P = ∅ by simp, card_univ, card_empty,
      Nat.add_zero, card_image_of_injective _ hi, card_univ,
      ← Fintype.card_coe, ← Fintype.card_congr L] at hpart
    unfold Picks at hpart
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_bool] at hpart
    unfold Links Halves
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    linarith

def anchor (B : Board X Y E s t) : Halves E Y s → X ⊕ Y :=
  Sum.elim (fun e => .inl (B.L e)) (fun z => .inr z.1)

omit [DecidableEq E] in
lemma anchor_count (B : Board X Y E s t) (v : X ⊕ Y) :
    (univ.filter (fun e => anchor B e = v)).card = s := by
  unfold anchor
  rw [sum_fiber]
  cases v with
  | inl x => simpa using B.left_deg x
  | inr y =>
    have hb : Function.Bijective (fun z : Y × Fin s => (z.1, z.2)) :=
      Function.bijective_id
    simpa using fiber_of_pair (fun z : Y × Fin s => z.1) Prod.snd hb y

end BAM.Far

namespace BAM.Far
open Finset

lemma complementary {H A V : Type} [Fintype H] [Fintype A] [Fintype V]
    [DecidableEq A] [DecidableEq V] {s : ℕ} (a : H → A) (u : H → V)
    (he : Even s) (ha : ∀ x, (univ.filter (fun e => a e = x)).card = 2)
    (hu : ∀ v, (univ.filter (fun e => u e = v)).card = s) :
    ∃ c : H → Fin s, Function.Bijective (fun e => (u e, c e)) ∧
      ∀ i j, a i = a j → i ≠ j → (c i).val + (c j).val = s-1 := by
  obtain ⟨d, hd⟩ := he
  obtain ⟨j, b, h1, h2, h3⟩ := even_factors a u d ha (fun v => by rw [hu]; omega)
  let c := fun i => (⟨if b i then s - 1 - (j i).val else (j i).val, by
    have hlt := (j i).isLt
    split <;> omega⟩ : Fin s)
  refine ⟨c, ?_, ?_⟩
  · apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by rw [fiber_total u _ hu, Fintype.card_prod, Fintype.card_fin]⟩
    intro x y h
    have hxy : (c x).val = (c y).val := congrArg (fun p => p.2.val) h
    have hx := (j x).isLt
    have hy := (j y).isLt
    apply h2.1
    refine Prod.ext (show u x = u y from congrArg Prod.fst h) ?_
    dsimp only [c] at hxy
    dsimp only
    cases bx : b x <;> cases by' : b y <;> simp only [bx, by', Bool.false_eq_true,
      ite_true, ite_false] at hxy
    · exact Prod.ext (show j x = j y from Fin.ext (by omega)) rfl
    · omega
    · omega
    · exact Prod.ext (show j x = j y from Fin.ext (by omega)) rfl
  · intro i i' he hne
    have hb : b i ≠ b i' := fun h => hne (h1.1 (Prod.ext he h))
    have hj := h3 i i' he
    have hlt := (j i').isLt
    dsimp only [c]
    rw [hj]
    cases hi : b i <;> cases hi' : b i' <;> simp [hi, hi'] at hb ⊢ <;> omega

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {s t : ℕ}

def offsets (s : ℕ) := ∑ i : Fin s, i.val

structure Color (B : Board X Y E s t) where
  val : E → Fin s
  bij : Function.Bijective (fun e => (B.L e, val e))
  hit : ∀ y i, ∃ e, B.R e = y ∧ val e = i
  floor : ∀ y, offsets s + (s-1) ≤ ∑ e with B.R e = y, (val e).val

lemma colorable (B : Board X Y E s t) (he : Even s) (ht : s+2 ≤ t) :
    Nonempty (Color B) := by
  classical
  obtain ⟨P, hi, hp⟩ := choose_picks B ht
  obtain ⟨k, ⟨L⟩⟩ := unused_pairing B he P hi
  let M := Equiv.ofBijective _ (pack_bijective P hi L)
  let a := fun h => (M.symm h).1
  have ha : ∀ z, (univ.filter (fun h => a h = z)).card = 2 := by
    intro z
    have hb : Function.Bijective (fun h => (a h, (M.symm h).2)) := M.symm.bijective
    rw [fiber_of_pair a _ hb, Fintype.card_bool]
  obtain ⟨c, hc, hsum⟩ := complementary a (anchor B) he ha (anchor_count B)
  have hpair (z : Links Y s k) :
      (c (pack P L (z,false))).val + (c (pack P L (z,true))).val = s-1 := by
    apply hsum
    · change (M.symm (M (z,false))).1 = (M.symm (M (z,true))).1
      rw [M.symm_apply_apply, M.symm_apply_apply]
    · exact fun h => Bool.false_ne_true (congrArg Prod.snd (M.injective h))
  let f := fun e => c (.inl e)
  have hmain (y : Y) : Function.Bijective (fun i : Fin s => f (P (y,.inl i))) := by
    apply Finite.injective_iff_bijective.mp
    intro i j hij
    have h1 : (f (P (y,.inl i))).val + (c (.inr (y,i))).val = s-1 :=
      hpair (.inl (y,i))
    have h2 : (f (P (y,.inl j))).val + (c (.inr (y,j))).val = s-1 :=
      hpair (.inl (y,j))
    have heq : c (.inr (y,i)) = c (.inr (y,j)) := by
      dsimp only at hij
      rw [hij] at h1
      exact Fin.ext (by omega)
    have he' : (Sum.inr (y,i) : Halves E Y s) = .inr (y,j) := hc.1 (Prod.ext rfl heq)
    exact congrArg Prod.snd (Sum.inr.inj he')
  refine ⟨⟨f, ?_, ?_, ?_⟩⟩
  · apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by rw [B.card_left, Fintype.card_prod, Fintype.card_fin]⟩
    intro e e' h
    have hL : B.L e = B.L e' := congrArg Prod.fst h
    have hc' : f e = f e' := congrArg Prod.snd h
    exact Sum.inl.inj (hc.1 (a₁ := .inl e) (a₂ := .inl e') (Prod.ext (congrArg Sum.inl hL) hc'))
  · intro y i
    obtain ⟨j, hj⟩ := (hmain y).2 i
    exact ⟨P (y,.inl j), hp _, hj⟩
  · intro y
    let T := fun i => P (y,i)
    have ht' : Function.Injective T := fun _ _ h => congrArg Prod.snd (hi h)
    have hs' : univ.image T ⊆ univ.filter (fun e => B.R e = y) := by
      intro e he'
      obtain ⟨i, -, rfl⟩ := mem_image.mp he'
      exact mem_filter.mpr ⟨mem_univ _, hp _⟩
    apply le_trans _ (sum_le_sum_of_subset hs')
    rw [sum_image ht'.injOn, Fintype.sum_sum_type]
    have hmain' : (∑ i : Fin s, (f (T (.inl i))).val) = offsets s :=
      Equiv.sum_comp (Equiv.ofBijective _ (hmain y)) (fun i => i.val)
    have hext : (∑ i : Bool, (f (T (.inr i))).val) = s-1 := by
      rw [Fintype.sum_bool, Nat.add_comm]
      exact hpair (.inr (.inl y))
    rw [hmain', hext]

end BAM.Far

namespace BAM.Far
variable {Y X : Type} [Fintype Y] {n : ℕ}

/-- A rank order with an arbitrary but fixed tie break. -/
lemma sorted_rank (a : Y → ℕ) :
    ∃ g : Y ≃ Fin (Fintype.card Y), ∀ x y, g x < g y → a x ≤ a y := by
  let f := Fintype.equivFin Y
  let key := fun x => a x * Fintype.card Y + (f x).val
  have hlt (x y) (h : a x < a y) : key x < key y := by
    have hm := Nat.mul_le_mul_right (Fintype.card Y) (show a x + 1 ≤ a y from h)
    rw [Nat.succ_mul] at hm
    have hx := (f x).isLt
    unfold key
    omega
  have hi : Function.Injective key := by
    intro x y he
    rcases lt_trichotomy (a x) (a y) with h|h|h
    · exact (ne_of_lt (hlt x y h) he).elim
    · unfold key at he
      rw [h] at he
      exact f.injective (Fin.ext (by omega))
    · exact (ne_of_lt (hlt y x h) he.symm).elim
  letI : LinearOrder Y := LinearOrder.lift' key hi
  let e := (monoEquivOfFin Y rfl).symm
  refine ⟨e.toEquiv, fun x y h => ?_⟩
  have hk : key x < key y := show x < y from e.lt_iff_lt.mp h
  exact le_of_not_gt (fun h => (not_lt_of_ge hk.le) (hlt _ _ h))

omit [Fintype Y] in
lemma permute_range (m : Y → X) (hm : Function.Injective m) (r : X ≃ Fin n)
    (σ : Equiv.Perm Y) :
    ∃ q : X ≃ Fin n, (∀ y, q (m y) = r (m (σ y))) ∧
      ∀ x, x ∉ Set.range m → q x = r x := by
  classical
  let t := fun x => if h : x ∈ Set.range m then m (σ h.choose) else x
  have ht (y) : t (m y) = m (σ y) := by
    have h : m y ∈ Set.range m := ⟨y,rfl⟩
    rw [show t (m y) = m (σ h.choose) from dite_eq_left h]
    exact congrArg (fun z => m (σ z)) (hm h.choose_spec)
  have hu (x) (h : x ∉ Set.range m) : t x = x := dite_eq_right h
  have hb : Function.Bijective t := by
    constructor
    · intro x y he
      by_cases hx : x ∈ Set.range m <;> by_cases hy : y ∈ Set.range m
      · obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, rfl⟩ := hy
        rw [ht, ht] at he
        exact congrArg m (σ.injective (hm he))
      · obtain ⟨i, rfl⟩ := hx
        rw [ht, hu _ hy] at he
        exact (hy ⟨_, he⟩).elim
      · obtain ⟨j,rfl⟩ := hy
        rw [hu _ hx, ht] at he
        exact (hx ⟨_, he.symm⟩).elim
      · rwa [hu _ hx, hu _ hy] at he
    · intro x
      by_cases hx : x ∈ Set.range m
      · obtain ⟨i, rfl⟩ := hx
        exact ⟨m (σ.symm i), by rw [ht, σ.apply_symm_apply]⟩
      · exact ⟨x, hu x hx⟩
  exact ⟨(Equiv.ofBijective t hb).trans r, fun y => congrArg r (ht y), fun x h => congrArg r (hu x h)⟩

lemma rank_last (m : Y → X) (hm : Function.Injective m) (r : X ≃ Fin n) (a : Y → ℕ) :
    ∃ q : X ≃ Fin n, (∀ x, x ∉ Set.range m → q x = r x) ∧
      Function.Injective (fun y => a y + (q (m y)).val) := by
  obtain ⟨f, hf⟩ := sorted_rank a
  obtain ⟨g, hg⟩ := sorted_rank (fun y => (r (m y)).val)
  let σ := f.trans g.symm
  obtain ⟨q, hq, hq'⟩ := permute_range m hm r σ
  have hlt (x y) (h : f x < f y) :
      a x + (q (m x)).val < a y + (q (m y)).val := by
    have ha := hf x y h
    have hb := hg (σ x) (σ y) (by simpa [σ] using h)
    have hc : (q (m x)).val ≠ (q (m y)).val :=
      fun h' => h.ne (congrArg f (hm (q.injective (Fin.ext h'))))
    rw [← hq, ← hq] at hb
    omega
  refine ⟨q, hq', ?_⟩
  intro x y h
  rcases lt_trichotomy (f x) (f y) with h1|h1|h1
  · exact (ne_of_lt (hlt x y h1) h).elim
  · exact f.injective h1
  · exact (ne_of_lt (hlt y x h1) h.symm).elim

end BAM.Far

namespace BAM.Far.Color
open Finset

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {s t : ℕ}
    {B : Board X Y E s t} (C : Color B)

def label (F : Fin s → (X ≃ Fin (Fintype.card X))) (e : E) : ℕ :=
  (C.val e).val * Fintype.card X + (F (C.val e) (B.L e)).val + 1

lemma label_bij (F : Fin s → (X ≃ Fin (Fintype.card X))) :
    Set.BijOn (C.label F) Set.univ (Set.Icc 1 (Fintype.card E)) := by
  have hb (e) : C.label F e ∈ Set.Icc 1 (Fintype.card E) := by
    have hlt := (F (C.val e) (B.L e)).isLt
    have hle := Nat.mul_le_mul_right (Fintype.card X)
      (show (C.val e).val + 1 ≤ s from (C.val e).isLt)
    rw [Nat.succ_mul, Nat.mul_comm s, ← B.card_left] at hle
    rw [Set.mem_Icc]
    unfold label
    omega
  have hlo (e e') (h : (C.val e).val < (C.val e').val) :
      C.label F e < C.label F e' := by
    have hle := Nat.mul_le_mul_right (Fintype.card X)
      (show (C.val e).val + 1 ≤ (C.val e').val from h)
    rw [Nat.succ_mul] at hle
    have hlt := (F (C.val e) (B.L e)).isLt
    unfold label
    omega
  have hi : Function.Injective (C.label F) := by
    intro e e' he
    have hc : C.val e = C.val e' := by
      apply Fin.ext
      rcases lt_trichotomy (C.val e).val (C.val e').val with h|h|h
      · exact (ne_of_lt (hlo _ _ h) he).elim
      · exact h
      · exact (ne_of_lt (hlo _ _ h) he.symm).elim
    unfold label at he
    rw [hc] at he
    have hL : B.L e = B.L e' := (F (C.val e')).injective (Fin.ext (by omega))
    exact C.bij.1 (Prod.ext hL hc)
  have hm : univ.image (C.label F) = Icc 1 (Fintype.card E) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨e, -, rfl⟩ := mem_image.mp ha
      exact mem_Icc.mpr (hb e)
    · rw [card_image_of_injective _ hi, card_univ, Nat.card_Icc]; omega
  refine ⟨fun e _ => hb e, hi.injOn, ?_⟩
  intro z hz
  obtain ⟨e, -, he⟩ := mem_image.mp (show z ∈ univ.image (C.label F) by
    rw [hm]; exact mem_Icc.mpr hz)
  exact ⟨e, Set.mem_univ _, he⟩

omit [Fintype Y] [DecidableEq E] in
lemma left_sum (F : Fin s → (X ≃ Fin (Fintype.card X))) (x : X) :
    (∑ e with B.L e = x, C.label F e) =
      offsets s * Fintype.card X + (∑ i, (F i x).val) + s := by
  calc
    _ = ∑ i : Fin s, (i.val * Fintype.card X + (F i x).val + 1) := by
      refine sum_bij (fun e _ => C.val e) (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro e he e' he' h
        exact C.bij.1 (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) h)
      · intro i _
        obtain ⟨e, he⟩ := C.bij.2 (x,i)
        exact ⟨e, mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst he⟩, congrArg Prod.snd he⟩
      · intro e he
        rw [label, (mem_filter.mp he).2]
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_const, smul_eq_mul,
        card_univ, Fintype.card_fin, Nat.mul_one]
      rfl

omit [Fintype Y] [DecidableEq E] in
lemma right_floor (F : Fin s → (X ≃ Fin (Fintype.card X))) (y : Y) :
    offsets s * Fintype.card X + (s-1)*Fintype.card X + t ≤
      ∑ e with B.R e = y, C.label F e := by
  rw [← Nat.add_mul]
  have hle := Nat.mul_le_mul_right (Fintype.card X) (C.floor y)
  calc
    _ ≤ (∑ e with B.R e = y, (C.val e).val) * Fintype.card X + t :=
      Nat.add_le_add_right hle _
    _ = ∑ e with B.R e = y, ((C.val e).val * Fintype.card X + 1) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_one, B.right_deg, sum_mul]
    _ ≤ _ := sum_le_sum (by intro e _; unfold label; omega)

lemma right_injective (p : Fin s) (F : Fin s → (X ≃ Fin (Fintype.card X))) :
    ∃ q : X ≃ Fin (Fintype.card X),
      Function.Injective (fun y =>
        ∑ e with B.R e = y, C.label (fun i => if i = p then q else F i) e) := by
  choose m hm hp using fun y => C.hit y p
  let M := fun y => B.L (m y)
  have hi : Function.Injective M := by
    intro y y' he
    have h : m y = m y' := C.bij.1 (Prod.ext he ((hp y).trans (hp y').symm))
    exact (hm y).symm.trans ((congrArg B.R h).trans (hm y'))
  let T := fun y => univ.filter (fun e => B.R e = y)
  let a := fun y => (∑ e ∈ (T y).erase (m y), C.label F e) + p.val * Fintype.card X + 1
  obtain ⟨q, hq, hj⟩ := rank_last M hi (F p) a
  let G := fun i => if i = p then q else F i
  have hfix (y : Y) (e : E) (he : e ∈ (T y).erase (m y)) : C.label G e = C.label F e := by
    unfold label
    by_cases h : C.val e = p
    · have hn : B.L e ∉ Set.range M := by
        rintro ⟨z, hz⟩
        have hme : m z = e := C.bij.1 (Prod.ext hz ((hp z).trans h.symm))
        have hzy : z = y := (hm z).symm.trans ((congrArg B.R hme).trans
          (mem_filter.mp (mem_erase.mp he).2).2)
        exact (mem_erase.mp he).1 (hme.symm.trans (congrArg m hzy))
      rw [h, show G p = q from ite_eq_left rfl, hq (B.L e) hn]
    · simp only [G, ite_eq_right h]
  have ht (y) : (∑ e ∈ T y, C.label G e) = a y + (q (M y)).val := by
    have hmem : m y ∈ T y := mem_filter.mpr ⟨mem_univ _, hm y⟩
    rw [← sum_erase_add _ _ hmem, sum_congr rfl (hfix y), label, hp y,
      show G p = q from ite_eq_left rfl]
    unfold a M
    ac_rfl
  refine ⟨q, ?_⟩
  intro y z h
  exact hj ((ht y).symm.trans (h.trans (ht z)))

end BAM.Far.Color

/-!
Four distinguished blocks, with alternating complementary ranks on the rest.
Ranks are indexed from zero. A triple with constant sum is used on the odd
part, leaving only a possible exceptional rank at zero.
-/
namespace BAM.Far
open Finset

def middle (n i : ℕ) : ℕ :=
  if n % 2 = 0 then
    if i = 0 then 0 else if i ≤ n/2 then i + n/2 - 1 else i - n/2
  else
    if i ≤ n/2 then i + n/2 else i - n/2 - 1

def tripleSum (n i : ℕ) : ℕ := if n % 2 = 0 ∧ i = 0 then 0 else 3*(n/2)

def lastOfThree (n i : ℕ) := tripleSum n i - i - middle n i

lemma middle_bound {i n : ℕ} (h : i < n) : middle n i < n := by
  unfold middle; split_ifs <;> omega

lemma triple_val {i n : ℕ} (h : i < n) :
    i + middle n i + lastOfThree n i = tripleSum n i ∧ lastOfThree n i < n := by
  unfold lastOfThree tripleSum middle
  split_ifs <;> omega

lemma middle_inj {i j n : ℕ} (h : i < n) (k : j < n)
    (e : middle n i = middle n j) : i = j := by
  unfold middle at e
  split_ifs at e <;> omega

lemma lastOfThree_inj {i j n : ℕ} (h : i < n) (k : j < n)
    (e : lastOfThree n i = lastOfThree n j) : i = j := by
  have h1 := (triple_val h).1
  have h2 := (triple_val k).1
  rw [e] at h1
  unfold tripleSum middle at h1 h2
  split_ifs at h1 h2 <;> omega

noncomputable def middlePerm (n : ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => ⟨middle n i.val, middle_bound i.isLt⟩)
    (Finite.injective_iff_bijective.mp (fun i j e =>
      Fin.ext (middle_inj i.isLt j.isLt (congrArg Fin.val e))))

noncomputable def lastPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => ⟨lastOfThree n i.val, (triple_val i.isLt).2⟩)
    (Finite.injective_iff_bijective.mp (fun i j e =>
      Fin.ext (lastOfThree_inj i.isLt j.isLt (congrArg Fin.val e))))

abbrev Block (k : ℕ) := Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ (Fin k × Bool)

noncomputable def place {n k : ℕ} (q : Equiv.Perm (Fin n)) : Block k → Equiv.Perm (Fin n)
  | .inl _ => q
  | .inr (.inl _) => Equiv.refl _
  | .inr (.inr (.inl _)) => middlePerm n
  | .inr (.inr (.inr (.inl _))) => lastPerm n
  | .inr (.inr (.inr (.inr (_,false)))) => Equiv.refl _
  | .inr (.inr (.inr (.inr (_,true)))) => Fin.revPerm

lemma place_sum {n : ℕ} (k : ℕ) (q : Equiv.Perm (Fin n)) (i : Fin n) :
    (∑ b : Block k, (place q b i).val) =
      (q i).val + tripleSum n i.val + k * (n-1) := by
  have hp : (∑ z : Fin k × Bool, (place q (.inr (.inr (.inr (.inr z)))) i).val) =
      k * (n-1) := by
    rw [Fintype.sum_prod_type]
    apply Eq.trans (b := (∑ _ : Fin k, (n-1)))
    · refine sum_congr rfl fun z _ => ?_
      rw [Fintype.sum_bool]
      change n - (i.val + 1) + i.val = n - 1
      omega
    · simp
  unfold Block
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
      Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
      Fintype.sum_unique, hp]
  change (q i).val + (i.val + (middle n i.val + (lastOfThree n i.val + _))) = _
  have h := (triple_val i.isLt).1
  omega

lemma triple_gap {n : ℕ} (i j : Fin n) :
    tripleSum n i.val = tripleSum n j.val ∨
    tripleSum n i.val + n ≤ tripleSum n j.val ∨
    tripleSum n j.val + n ≤ tripleSum n i.val := by
  unfold tripleSum
  split_ifs <;> omega

end BAM.Far

namespace BAM.Far
open Finset

variable {X : Type} [Fintype X] {n s k : ℕ}

lemma block_plan (r : X ≃ Fin n) (u : Fin s ≃ Block k) :
    ∃ p : Fin s, ∃ F : Fin s → (X ≃ Fin n), ∀ q : X ≃ Fin n, ∀ x,
      (∑ i : Fin s, ((if i = p then q else F i) x).val) =
      (q x).val + tripleSum n (r x).val + k * (n-1) := by
  let p := u.symm (.inl ())
  let F := fun i => r.trans (place (Equiv.refl (Fin n)) (u i))
  refine ⟨p, F, ?_⟩
  intro q x
  let q' := r.symm.trans q
  have he (i : Fin s) :
      ((if i = p then q else F i) x).val = (place q' (u i) (r x)).val := by
    by_cases hi : i = p
    · subst i
      simp [p, place, q']
    · rw [ite_eq_right hi]
      change (place (Equiv.refl (Fin n)) (u i) (r x)).val = _
      cases h : u i with
      | inl a =>
        have hr := u.injective (show u i = u p by rw [h]; simp [p])
        exact (hi hr).elim
      | inr z =>
        rcases z with _|(_|(_|⟨j,b⟩))
        · rfl
        · rfl
        · rfl
        · cases b <;> rfl
  rw [sum_congr rfl (fun i _ => he i), Equiv.sum_comp u (fun j => (place q' j (r x)).val),
    place_sum]
  simp [q']

lemma plan (hs : 4 ≤ s) (he : Even s) (hn : Fintype.card X = n) :
    ∃ p : Fin s, ∃ F : Fin s → (X ≃ Fin n), ∀ q : X ≃ Fin n,
      Function.Injective (fun x => ∑ i : Fin s, ((if i = p then q else F i) x).val) ∧
      ∀ x, (∑ i : Fin s, ((if i = p then q else F i) x).val) ≤ (s-1)*n := by
  obtain ⟨d, hd⟩ := he
  let k := d-2
  have hsk : s = 4 + 2*k := by unfold k; omega
  let r := Fintype.equivFinOfCardEq hn
  have hc : Fintype.card (Fin s) = Fintype.card (Block k) := by
    unfold Block
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool,
      Fintype.card_fin]
    omega
  obtain ⟨p, F, hu⟩ := block_plan r (Fintype.equivOfCardEq hc)
  refine ⟨p, F, fun q => ⟨?_, ?_⟩⟩
  · intro x y e
    dsimp only at e
    rw [hu, hu] at e
    have hx := (q x).isLt
    have hy := (q y).isLt
    apply q.injective
    apply Fin.ext
    rcases triple_gap (r x) (r y) with h|h|h <;> omega
  · intro x
    rw [hu]
    have hx := (q x).isLt
    have htr : 2*tripleSum n (r x).val ≤ 3*n := by unfold tripleSum; split <;> omega
    rw [show s-1 = 3 + 2*k by omega, Nat.add_mul, Nat.mul_assoc]
    have hk : k*(n-1) ≤ k*n := Nat.mul_le_mul_left _ (by omega)
    omega

end BAM.Far

/-!
Yunfei Li, Strongly antimagic biregular bipartite graphs, Proposition 5.
The full block of colors and one complementary pair at each vertex on the
right already give a sufficient lower bound after all ranks are assigned.
-/
namespace BAM.Board
open Finset

theorem far_case {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {s t : ℕ}
    (B : Board X Y E s t) (hs : 4 ≤ s) (he : Even s) (ht : s+2 ≤ t) : B.Solved := by
  obtain ⟨C⟩ := Far.colorable B he ht
  obtain ⟨p, F, hF⟩ := Far.plan hs he (rfl : Fintype.card X = Fintype.card X)
  obtain ⟨q, hq⟩ := C.right_injective p F
  let G := fun i => if i = p then q else F i
  refine ⟨C.label G, C.label_bij G, ?_, hq, ?_⟩
  · intro x z h
    dsimp only at h
    rw [C.left_sum, C.left_sum] at h
    apply (hF q).1
    exact Nat.add_left_cancel (Nat.add_right_cancel h)
  · intro x y
    rw [C.left_sum]
    apply lt_of_lt_of_le _ (C.right_floor G y)
    have hle := (hF q).2 x
    change (∑ i : Fin s, (G i x).val) ≤ (s-1) * Fintype.card X at hle
    omega

end BAM.Board
