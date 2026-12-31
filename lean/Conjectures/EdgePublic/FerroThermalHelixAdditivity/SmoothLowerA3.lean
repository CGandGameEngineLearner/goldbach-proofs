import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerA1
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerA2

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroPermCmp

/-!
Window lower bound Case A (`xc * Q β l ≤ p ≤ η * V (torus l)`):
shifted longitudinal column products, `(Ex5)` estimates, projection-energy
and Bessel-Jensen inequalities, and `window_lower_A`,
following Chapter 30 §2 of LUOLINGc325/EDGE-Public
papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

section LowerA

/-! ### 1. Disjoint longitudinal column-shifted cube embeddings -/

def blkIdx (z : ℕ) := Fin z × Fin z × Fin z

instance (z : ℕ) : Fintype (blkIdx z) := inferInstanceAs (Fintype (Fin z × Fin z × Fin z))
instance (z : ℕ) : DecidableEq (blkIdx z) := inferInstanceAs (DecidableEq (Fin z × Fin z × Fin z))

def blkOff (l m z : ℕ) (s : Fin z × Fin z → ZMod (l + 3)) (b : blkIdx z) (a : X (rectBox (fun _ => m))) :
    X (torus l) :=
  fun i =>
    if i = 0 then s (b.2.1, b.2.2) + ((b.1.val * (l + 3) / z + (a 0).val : ℕ) : ZMod (l + 3))
    else if i = 1 then ((b.2.1.val * m + (a 1).val : ℕ) : ZMod (l + 3))
    else ((b.2.2.val * m + (a 2).val : ℕ) : ZMod (l + 3))

lemma div_step_ge {R z j : ℕ} (hz : 0 < z) : j * R / z + R / z ≤ (j + 1) * R / z := by
  have h1 := Nat.div_add_mod (j * R) z
  have h2 := Nat.div_add_mod R z
  rw [Nat.add_mul, one_mul]
  exact Nat.le_div_iff_mul_le hz |>.mpr (by nlinarith [Nat.zero_le (j * R % z), Nat.zero_le (R % z)])

lemma blkOff_slot_lt {l m z : ℕ} (hz : 0 < z) (hzm : z * m ≤ l + 3) (j : Fin z) (t : Fin m) :
    j.val * (l + 3) / z + t.val < l + 3 ∧
    j.val * m + t.val < l + 3 := by
  have h1 : (j.val + 1) * (l + 3) / z ≤ l + 3 := by
    have : (j.val + 1) * (l + 3) ≤ z * (l + 3) := Nat.mul_le_mul_right _ j.isLt
    exact (Nat.div_le_div_right this).trans (by rw [Nat.mul_div_right _ hz])
  have h2 : (l + 3) / z ≥ m := (Nat.le_div_iff_mul_le hz).mpr (by rwa [mul_comm])
  have h3 := div_step_ge (R := l + 3) (z := z) (j := j.val) hz
  have h4 : (j.val + 1) * m ≤ z * m := Nat.mul_le_mul_right _ j.isLt
  rw [Nat.add_mul, one_mul] at h4
  have h5 : j.val * (l + 3) / z + m ≤ (j.val + 1) * (l + 3) / z :=
    (show j.val * (l + 3) / z + m ≤ j.val * (l + 3) / z + (l + 3) / z by omega).trans h3
  exact ⟨by have := t.isLt; omega, by have := t.isLt; omega⟩

lemma blkOff_injective {l m z : ℕ} (hz : 0 < z) (hzm : z * m ≤ l + 3)
    (s : Fin z × Fin z → ZMod (l + 3)) :
    Function.Injective (fun p : blkIdx z × X (rectBox (fun _ => m)) => blkOff l m z s p.1 p.2) := by
  rintro ⟨⟨j0, j1, j2⟩, a⟩ ⟨⟨k0, k1, k2⟩, c⟩ h
  have h1 := congrArg ZMod.val (congr_fun h 1)
  have h2 := congrArg ZMod.val (congr_fun h 2)
  dsimp [blkOff] at h1 h2
  rw [ZMod.val_natCast_of_lt (blkOff_slot_lt hz hzm j1 (a 1)).2,
      ZMod.val_natCast_of_lt (blkOff_slot_lt hz hzm k1 (c 1)).2] at h1
  rw [ZMod.val_natCast_of_lt (blkOff_slot_lt hz hzm j2 (a 2)).2,
      ZMod.val_natCast_of_lt (blkOff_slot_lt hz hzm k2 (c 2)).2] at h2
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (a 0).isLt
  have hj1 : j1 = k1 := Fin.ext (by
    have := (a 1).isLt; have := (c 1).isLt; nlinarith)
  have ha1 : a 1 = c 1 := Fin.ext (by subst hj1; omega)
  have hj2 : j2 = k2 := Fin.ext (by
    have := (a 2).isLt; have := (c 2).isLt; nlinarith)
  have ha2 : a 2 = c 2 := Fin.ext (by subst hj2; omega)
  subst hj1 hj2
  have h0 := congr_fun h 0
  dsimp [blkOff] at h0
  have h0' := congrArg ZMod.val (add_left_cancel h0)
  rw [ZMod.val_natCast_of_lt (blkOff_slot_lt hz hzm j0 (a 0)).1,
      ZMod.val_natCast_of_lt (blkOff_slot_lt hz hzm k0 (c 0)).1] at h0'
  have hgap : (l + 3) / z ≥ m := (Nat.le_div_iff_mul_le hz).mpr (by rwa [mul_comm])
  have hmono : ∀ u v : ℕ, u < v → u * (l + 3) / z + m ≤ v * (l + 3) / z := fun u v huv => by
    have hstep := div_step_ge (R := l + 3) (z := z) (j := u) hz
    have hle : (u + 1) * (l + 3) / z ≤ v * (l + 3) / z :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ huv)
    omega
  have hj0 : j0 = k0 := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hmono j0.val k0.val hlt; have := (a 0).isLt; omega
    · have := hmono k0.val j0.val hgt; have := (c 0).isLt; omega
  subst hj0
  have ha0 : a 0 = c 0 := Fin.ext (by omega)
  have hac : a = c := funext fun i => by fin_cases i <;> first | exact ha0 | exact ha1 | exact ha2
  subst hac; rfl

/-- `blkOff` fits into `torus l` when `m < l + 3`. -/
lemma blkOff_fits' {l m z k : ℕ} (hmlt : m < l + 3)
    (s : Fin z × Fin z → ZMod (l + 3)) (b : blkIdx z) :
    Fits (rectBox (fun _ => m)) (torus l) k (blkOff l m z s b) := by
  obtain ⟨b0, b1, b2⟩ := b
  constructor
  · intro ⟨x, i⟩
    by_cases hlt : (x i).val + 1 < m
    · right
      change blkOff l m z s (b0, b1, b2) (Function.update (β := fun _ => Fin m) x i (nextSite (x i))) =
        tip (l := torus l) (blkOff l m z s (b0, b1, b2) x, i)
      have hns : nextSite (x i) = ⟨(x i).val + 1, hlt⟩ := by unfold nextSite; exact dite_eq_left hlt
      rw [hns]; funext r
      change blkOff l m z s (b0, b1, b2) (Function.update (β := fun _ => Fin m) x i ⟨(x i).val + 1, hlt⟩) r =
        blkOff l m z s (b0, b1, b2) x r + (if r = i then 1 else 0)
      by_cases hri : r = i
      · subst hri
        fin_cases r
        · simp only [blkOff, Fin.zero_eta, ite_true]
          rw [show Function.update x 0 ⟨(x 0).val + 1, hlt⟩ 0 = ⟨(x 0).val + 1, hlt⟩ from Function.update_self 0 _ x]
          push_cast; ring
        · simp only [blkOff, Fin.mk_one, ite_false, ite_true, one_ne_zero]
          rw [show Function.update x 1 ⟨(x 1).val + 1, hlt⟩ 1 = ⟨(x 1).val + 1, hlt⟩ from Function.update_self 1 _ x]
          push_cast; ring
        · simp only [blkOff, Fin.reduceFinMk, ite_false, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
          rw [show Function.update x 2 ⟨(x 2).val + 1, hlt⟩ 2 = ⟨(x 2).val + 1, hlt⟩ from Function.update_self 2 _ x]
          push_cast; ring
      · fin_cases r
        · simp only [blkOff, Fin.zero_eta, ite_true, add_zero]
          rw [show Function.update x i ⟨(x i).val + 1, hlt⟩ 0 = x 0 from Function.update_of_ne hri _ x,
              ite_eq_right (show (0 : Fin 3) ≠ i from hri), add_zero]
        · simp only [blkOff, Fin.mk_one, ite_false, ite_true, one_ne_zero, add_zero]
          rw [show Function.update x i ⟨(x i).val + 1, hlt⟩ 1 = x 1 from Function.update_of_ne hri _ x,
              ite_eq_right (show (1 : Fin 3) ≠ i from hri), add_zero]
        · simp only [blkOff, Fin.reduceFinMk, ite_false, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, add_zero]
          rw [show Function.update x i ⟨(x i).val + 1, hlt⟩ 2 = x 2 from Function.update_of_ne hri _ x,
              ite_eq_right (show (2 : Fin 3) ≠ i from hri), add_zero]
    · left
      change x = Function.update (β := fun _ => Fin m) x i (nextSite (x i))
      have hns : nextSite (x i) = x i := by unfold nextSite; exact dite_eq_right hlt
      rw [hns]; funext r; by_cases hri : r = i
      · subst hri; exact (Function.update_self (β := fun _ => Fin m) r (x r) x).symm
      · exact (Function.update_of_ne (β := fun _ => Fin m) hri (x i) x).symm
  · right
    intro x i hloop
    have hlast : (x i).val + 1 = m := by
      by_contra hne
      have hlt : (x i).val + 1 < m := by have := (x i).isLt; dsimp at this; omega
      change x = Function.update (β := fun _ => Fin m) x i (nextSite (x i)) at hloop
      have hns : nextSite (x i) = ⟨(x i).val + 1, hlt⟩ := by unfold nextSite; exact dite_eq_left hlt
      rw [hns] at hloop
      have := congrArg Fin.val (congr_fun hloop i)
      rw [Function.update_self (β := fun _ => Fin m) i ⟨(x i).val + 1, hlt⟩ x] at this
      dsimp at this; omega
    right; rintro ⟨y, hy⟩
    have hci := congr_fun hy i
    change blkOff l m z s (b0, b1, b2) y i = blkOff l m z s (b0, b1, b2) x i + (if i = i then 1 else 0) at hci
    simp only [ite_true] at hci
    have hdiff : ((y i).val : ZMod (l + 3)) = ((x i).val : ZMod (l + 3)) + 1 := by
      fin_cases i
      · change ((y 0).val : ZMod (l + 3)) = ((x 0).val : ZMod (l + 3)) + 1
        simp only [blkOff, Fin.zero_eta, ite_true, Nat.cast_add] at hci
        linear_combination hci
      · change ((y 1).val : ZMod (l + 3)) = ((x 1).val : ZMod (l + 3)) + 1
        simp only [blkOff, Fin.mk_one, ite_false, ite_true, one_ne_zero, Nat.cast_add] at hci
        linear_combination hci
      · change ((y 2).val : ZMod (l + 3)) = ((x 2).val : ZMod (l + 3)) + 1
        simp only [blkOff, Fin.reduceFinMk, ite_false, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, Nat.cast_add] at hci
        linear_combination hci
    have hval := congrArg ZMod.val hdiff
    rw [ZMod.val_natCast_of_lt (lt_trans (y i).isLt hmlt),
        show ((x i).val : ZMod (l + 3)) + 1 = (((x i).val + 1 : ℕ) : ZMod (l + 3)) by push_cast; rfl,
        ZMod.val_natCast_of_lt (by omega)] at hval
    have hyi : (y i).val < m := (y i).isLt; omega

/-! ### 2. Product state over `blkIdx z` disjoint embedded cubes -/

noncomputable def prodBlocks {l m z : ℕ} (hz : 0 < z) (hzm : z * m ≤ l + 3)
    (s : Fin z × Fin z → ZMod (l + 3))
    (f : blkIdx z → Config (rectBox (fun _ => m)) → ℝ) : CState l :=
  fun A =>
    if A ⊆ Finset.univ.image (fun p : blkIdx z × X (rectBox (fun _ => m)) => blkOff l m z s p.1 p.2) then
      ∏ b : blkIdx z, (f b (Finset.univ.filter fun a => blkOff l m z s b a ∈ A) : ℂ)
    else 0

lemma prodBlocks_supp {l m z : ℕ} (hz : 0 < z) (hzm : z * m ≤ l + 3)
    (s : Fin z × Fin z → ZMod (l + 3))
    (k : blkIdx z → ℕ) (f : blkIdx z → Config (rectBox (fun _ => m)) → ℝ)
    (htop : ∀ b, Top (k b) (f b)) :
    ∀ A, A.card ≠ ∑ b, k b → prodBlocks hz hzm s f A = 0 := by
  intro A hA; unfold prodBlocks
  by_cases hsub : A ⊆ Finset.univ.image (fun p : blkIdx z × X (rectBox (fun _ => m)) => blkOff l m z s p.1 p.2)
  · rw [ite_eq_left hsub]
    have hcard_eq : A.card = ∑ b : blkIdx z, (Finset.univ.filter fun a => blkOff l m z s b a ∈ A).card := by
      have hinj := blkOff_injective hz hzm s
      have hbi : A = (Finset.univ.filter fun p : blkIdx z × X (rectBox (fun _ => m)) => blkOff l m z s p.1 p.2 ∈ A).image
          (fun p => blkOff l m z s p.1 p.2) := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx; obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (hsub hx); exact ⟨p, hp.symm ▸ hx, hp⟩
        · rintro ⟨p, hp, rfl⟩; exact hp
      calc A.card
          = ((Finset.univ.filter fun p : blkIdx z × X (rectBox (fun _ => m)) => blkOff l m z s p.1 p.2 ∈ A).image
              (fun p => blkOff l m z s p.1 p.2)).card := congrArg Finset.card hbi
        _ = (Finset.univ.filter fun p : blkIdx z × X (rectBox (fun _ => m)) => blkOff l m z s p.1 p.2 ∈ A).card :=
              Finset.card_image_of_injective _ hinj
        _ = ∑ b : blkIdx z, (Finset.univ.filter fun a => blkOff l m z s b a ∈ A).card := by
              simp_rw [Finset.card_filter, Fintype.sum_prod_type]
    by_contra hne
    have hall : ∀ b, (Finset.univ.filter fun a => blkOff l m z s b a ∈ A).card = k b := fun b => by
      by_contra hcb
      apply hne
      exact Finset.prod_eq_zero (Finset.mem_univ b) (by exact_mod_cast (htop b).1 _ hcb)
    exact hA (hcard_eq.trans (Finset.sum_congr rfl fun b _ => hall b))
  · rw [ite_eq_right hsub]

private lemma pull_insert_self {l m z : ℕ} (hz : 0 < z) (hzm : z * m ≤ l + 3)
    (s : Fin z × Fin z → ZMod (l + 3)) (b b' : blkIdx z) (a : X (rectBox (fun _ => m)))
    (A : Config (torus l)) :
    (Finset.univ.filter fun c => blkOff l m z s b' c ∈ insert (blkOff l m z s b a) A) =
      if b' = b then insert a (Finset.univ.filter fun c => blkOff l m z s b' c ∈ A)
      else Finset.univ.filter fun c => blkOff l m z s b' c ∈ A := by
  have hinj := blkOff_injective hz hzm s
  ext c; by_cases hbb : b' = b
  · subst hbb; simp only [ite_true, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    exact or_congr_left ⟨fun h => (Prod.mk.inj (hinj h)).2, fun h => by rw [h]⟩
  · simp only [hbb, ite_false, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h => h.resolve_left fun he => hbb (Prod.mk.inj (hinj he)).1, Or.inr⟩

lemma prodBlocks_top {l m z : ℕ} (hz : 0 < z) (hzm : z * m ≤ l + 3)
    (s : Fin z × Fin z → ZMod (l + 3))
    (k : blkIdx z → ℕ) (f : blkIdx z → Config (rectBox (fun _ => m)) → ℝ)
    (htop : ∀ b, Top (k b) (f b)) :
    LpC (prodBlocks hz hzm s f) = 0 := by
  funext A; unfold LpC
  set S := Finset.univ.image (fun p : blkIdx z × X (rectBox (fun _ => m)) => blkOff l m z s p.1 p.2)
  by_cases hsub : A ⊆ S
  · have hsum_eq : ∑ x : X (torus l), (if x ∈ A then (0 : ℂ) else prodBlocks hz hzm s f (insert x A)) =
        ∑ p : blkIdx z × X (rectBox (fun _ => m)),
          if blkOff l m z s p.1 p.2 ∈ A then (0 : ℂ) else prodBlocks hz hzm s f (insert (blkOff l m z s p.1 p.2) A) := by
      have hout : ∑ x ∈ Finset.univ.filter (fun x => x ∉ S),
          (if x ∈ A then (0 : ℂ) else prodBlocks hz hzm s f (insert x A)) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hns : ¬(insert x A ⊆ S) := fun h => (Finset.mem_filter.mp hx).2 (h (Finset.mem_insert_self x A))
          by_cases hxa : x ∈ A
          · simp [hxa]
          · simp only [hxa, ite_false]; unfold prodBlocks; exact ite_eq_right hns
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ S), hout, add_zero]
      exact (Finset.sum_bij (fun p _ => blkOff l m z s p.1 p.2)
        (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩)
        (fun _ _ _ _ h => blkOff_injective hz hzm s h)
        (fun x hx => by
          obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2
          exact ⟨p, Finset.mem_univ p, hp⟩)
        (fun _ _ => rfl)).symm
    rw [hsum_eq, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun b _ => ?_
    let pull := fun b' => Finset.univ.filter fun c : X (rectBox (fun _ => m)) => blkOff l m z s b' c ∈ A
    have hprod_t : ∀ a : X (rectBox (fun _ => m)),
        (if blkOff l m z s b a ∈ A then (0 : ℂ) else prodBlocks hz hzm s f (insert (blkOff l m z s b a) A)) =
        (∏ b' ∈ Finset.univ.erase b, (f b' (pull b') : ℂ)) *
          (if a ∈ pull b then (0 : ℂ) else (f b (insert a (pull b)) : ℂ)) := fun a => by
      have hm : blkOff l m z s b a ∈ A ↔ a ∈ pull b := by simp [pull]
      by_cases ha : a ∈ pull b
      · simp [hm.mpr ha, ha]
      · simp only [mt hm.mp ha, ha, ite_false]
        have hins : insert (blkOff l m z s b a) A ⊆ S :=
          Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.mem_univ (b, a))) hsub
        unfold prodBlocks; rw [ite_eq_left hins, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
        have hb := pull_insert_self hz hzm s b b a A; simp only [ite_true] at hb
        rw [hb, mul_comm]; congr 1
        refine Finset.prod_congr rfl fun b' hb' => ?_
        have hne : b' ≠ b := (Finset.mem_erase.mp hb').1
        have hp := pull_insert_self hz hzm s b b' a A; simp only [hne, ite_false] at hp
        rw [hp]
    simp_rw [hprod_t, ← Finset.mul_sum]
    have ht0 : ∑ a : X (rectBox (fun _ => m)), (if a ∈ pull b then (0 : ℂ) else (f b (insert a (pull b)) : ℂ)) = 0 := by
      have h := congrArg Complex.ofReal ((htop b).2 (pull b))
      simpa only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero] using h
    rw [ht0, mul_zero]
  · refine Finset.sum_eq_zero fun x _ => ?_
    have hns : ¬(insert x A ⊆ S) := fun h => hsub (Finset.Subset.trans (Finset.subset_insert x A) h)
    by_cases hx : x ∈ A
    · simp [hx]
    · simp only [hx, ite_false]; unfold prodBlocks; exact ite_eq_right hns

/-- Equivalence between configurations supported on `range (blkOff)` and tuples of block configs. -/
noncomputable def blkCfgEquiv {l m z : ℕ} (hz : 0 < z) (hzm : z * m ≤ l + 3)
    (s : Fin z × Fin z → ZMod (l + 3)) :
    (blkIdx z → Config (rectBox (fun _ => m))) ≃
      { A : Config (torus l) //
        A ⊆ Finset.univ.image (fun p : blkIdx z × X (rectBox (fun _ => m)) => blkOff l m z s p.1 p.2) } where
  toFun C :=
    ⟨Finset.univ.biUnion fun b => (C b).image (blkOff l m z s b), fun x hx => by
      obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (b, a))⟩
  invFun A b := Finset.univ.filter fun a => blkOff l m z s b a ∈ A.1
  left_inv C := by
    funext b; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨b', c, hc, he⟩
      have := Prod.mk.inj (blkOff_injective hz hzm s he)
      rw [← this.1, ← this.2]; exact hc
    · intro ha; exact ⟨b, a, ha, rfl⟩
  right_inv A := Subtype.ext <| by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, a, ha, rfl⟩; exact ha
    · intro hx; obtain ⟨⟨b, a⟩, _, hp⟩ := Finset.mem_image.mp (A.2 hx)
      exact ⟨b, a, hp.symm ▸ hx, hp⟩

lemma prodBlocks_cnormSq {l m z : ℕ} (hz : 0 < z) (hzm : z * m ≤ l + 3)
    (s : Fin z × Fin z → ZMod (l + 3))
    (f : blkIdx z → Config (rectBox (fun _ => m)) → ℝ) :
    cnormSq (prodBlocks hz hzm s f) = ∏ b : blkIdx z, mass (f b) := by
  set S := Finset.univ.image (fun p : blkIdx z × X (rectBox (fun _ => m)) => blkOff l m z s p.1 p.2)
  unfold cnormSq
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config (torus l) => A ⊆ S))
    (fun A _ hna => by
      unfold prodBlocks
      rw [ite_eq_right (fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]; simp)]
  have h1 : ∑ A ∈ Finset.univ.filter (fun A : Config (torus l) => A ⊆ S),
        ‖prodBlocks hz hzm s f A‖ ^ 2 =
      ∑ C : blkIdx z → Config (rectBox (fun _ => m)), ∏ b : blkIdx z, f b (C b) ^ 2 := by
    refine (Finset.sum_bij (fun C _ => (blkCfgEquiv hz hzm s C).1)
      (fun C _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (blkCfgEquiv hz hzm s C).2⟩)
      (fun C1 _ C2 _ he => (blkCfgEquiv hz hzm s).injective (Subtype.ext he))
      (fun A hA => ⟨(blkCfgEquiv hz hzm s).symm ⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _,
        congrArg Subtype.val ((blkCfgEquiv hz hzm s).apply_symm_apply _)⟩)
      (fun C _ => by
        unfold prodBlocks; rw [ite_eq_left (blkCfgEquiv hz hzm s C).2, norm_prod, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun b _ => ?_
        have hinv : (Finset.univ.filter fun a => blkOff l m z s b a ∈ (blkCfgEquiv hz hzm s C).1) = C b :=
          congr_fun ((blkCfgEquiv hz hzm s).left_inv C) b
        rw [hinv, Complex.norm_real, Real.norm_eq_abs, sq_abs])).symm
  rw [h1, show (∑ C : blkIdx z → Config (rectBox (fun _ => m)), ∏ b : blkIdx z, f b (C b) ^ 2) =
      ∏ b : blkIdx z, ∑ A : Config (rectBox (fun _ => m)), f b A ^ 2 from
      (Fintype.prod_sum (fun b A => f b A ^ 2)).symm]
  exact Finset.prod_congr rfl fun b _ => by unfold mass dotProduct; exact Finset.sum_congr rfl fun _ _ => sq _

/-- Iterated Bessel inequality over a finite product of frames on `blkIdx z`. -/
lemma prodBlocks_bessel {l m z : ℕ} (hz : 0 < z) (hzm : z * m ≤ l + 3)
    (s : Fin z × Fin z → ZMod (l + 3))
    (I : blkIdx z → Type) [∀ b, Fintype (I b)]
    (f : (b : blkIdx z) → I b → Config (rectBox (fun _ => m)) → ℝ)
    (hbess : ∀ b w, ∑ i : I b, dotProduct w (f b i) ^ 2 ≤ mass w)
    (w : CState l) :
    ∑ α : (∀ b : blkIdx z, I b),
      ‖cdot w (prodBlocks hz hzm s (fun b => f b (α b)))‖ ^ 2 ≤ cnormSq w := by
  have hreal : ∀ (v : Config (torus l) → ℝ),
      ∑ α : (∀ b : blkIdx z, I b),
        (∑ A : Config (torus l), v A * (prodBlocks hz hzm s (fun b => f b (α b)) A).re) ^ 2 ≤
      mass v := by
    intro v
    set S := Finset.univ.image (fun p : blkIdx z × X (rectBox (fun _ => m)) => blkOff l m z s p.1 p.2)
    let g : (blkIdx z → Config (rectBox (fun _ => m))) → ℝ :=
      fun C => v (blkCfgEquiv hz hzm s C).1
    have hdot_eq : ∀ α : (∀ b, I b),
        ∑ A : Config (torus l), v A * (prodBlocks hz hzm s (fun b => f b (α b)) A).re =
        ∑ C : blkIdx z → Config (rectBox (fun _ => m)), g C * ∏ b, f b (α b) (C b) := fun α => by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config (torus l) => A ⊆ S))
        (fun A _ hna => by
          unfold prodBlocks
          rw [ite_eq_right (fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]; simp)]
      refine (Finset.sum_bij (fun C _ => (blkCfgEquiv hz hzm s C).1)
        (fun C _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (blkCfgEquiv hz hzm s C).2⟩)
        (fun C1 _ C2 _ he => (blkCfgEquiv hz hzm s).injective (Subtype.ext he))
        (fun A hA => ⟨(blkCfgEquiv hz hzm s).symm ⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _,
          congrArg Subtype.val ((blkCfgEquiv hz hzm s).apply_symm_apply _)⟩)
        (fun C _ => by
          unfold prodBlocks; rw [ite_eq_left (blkCfgEquiv hz hzm s C).2]; congr 1
          have hprod_re : (∏ b : blkIdx z, (f b (α b) (Finset.univ.filter fun a =>
              blkOff l m z s b a ∈ (blkCfgEquiv hz hzm s C).1) : ℂ)).re =
              ∏ b : blkIdx z, f b (α b) (C b) := by
            rw [← Complex.ofReal_prod, Complex.ofReal_re]
            exact Finset.prod_congr rfl fun b _ => by
              have hinv : (Finset.univ.filter fun a => blkOff l m z s b a ∈ (blkCfgEquiv hz hzm s C).1) = C b :=
                congr_fun ((blkCfgEquiv hz hzm s).left_inv C) b
              rw [hinv]
          exact hprod_re.symm)).symm
    simp_rw [hdot_eq]
    have hgen : ∀ (T : Finset (blkIdx z)) (h : (T → Config (rectBox (fun _ => m))) → ℝ),
        ∑ α : (∀ b : T, I b.1),
          (∑ C : T → Config (rectBox (fun _ => m)), h C * ∏ b : T, f b.1 (α b) (C b)) ^ 2 ≤
        ∑ C : T → Config (rectBox (fun _ => m)), h C ^ 2 := by
      intro T; induction T using Finset.induction_on with
      | empty =>
        intro h; simp only [Fintype.card_eq_zero, Finset.univ_unique, Finset.prod_empty,
          mul_one, Finset.sum_singleton]
        rw [Finset.prod_eq_one fun b _ => (nomatch b.2), mul_one]
      | @insert b T' hb ih =>
        intro h
        let eI : (∀ x : ↥(insert b T'), I x.1) ≃ I b × (∀ x : ↥T', I x.1) :=
          { toFun := fun α => (α ⟨b, Finset.mem_insert_self _ _⟩, fun x => α ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
            invFun := fun ⟨ib, α'⟩ x => if hx : x.1 = b then cast (by rw [hx]) ib else α' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
            left_inv := fun α => funext fun ⟨x, hx⟩ => by
              by_cases hxb : x = b
              · subst hxb; simp
              · simp [hxb]
            right_inv := fun ⟨ib, α'⟩ => Prod.ext (by simp) (funext fun ⟨x, hx⟩ => by
              have hxb : x ≠ b := fun e => hb (e ▸ hx); simp [hxb]) }
        let eC : (↥(insert b T') → Config (rectBox (fun _ => m))) ≃
            Config (rectBox (fun _ => m)) × (↥T' → Config (rectBox (fun _ => m))) :=
          { toFun := fun C => (C ⟨b, Finset.mem_insert_self _ _⟩, fun x => C ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
            invFun := fun ⟨Cb, C'⟩ x => if hx : x.1 = b then Cb else C' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
            left_inv := fun C => funext fun ⟨x, hx⟩ => by
              by_cases hxb : x = b
              · subst hxb; simp
              · simp [hxb]
            right_inv := fun ⟨Cb, C'⟩ => Prod.ext (by simp) (funext fun ⟨x, hx⟩ => by
              have hxb : x ≠ b := fun e => hb (e ▸ hx); simp [hxb]) }
        rw [← Equiv.sum_comp eI.symm, Fintype.sum_prod_type]
        have hstep : ∀ (ib : I b) (α' : ∀ x : ↥T', I x.1),
            ∑ C : ↥(insert b T') → Config (rectBox (fun _ => m)), h C * ∏ x : ↥(insert b T'), f x.1 (eI.symm (ib, α') x) (C x) =
            ∑ C' : ↥T' → Config (rectBox (fun _ => m)),
              (∑ Cb, h (eC.symm (Cb, C')) * f b ib Cb) * ∏ x : ↥T', f x.1 (α' x) (C' x) := fun ib α' => by
          rw [← Equiv.sum_comp eC.symm, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun C' _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun Cb _ => ?_
          rw [mul_assoc]; congr 1
          have hps : ∏ x : ↥(insert b T'), f x.1 (eI.symm (ib, α') x) (eC.symm (Cb, C') x) =
              f b ib Cb * ∏ x : ↥T', f x.1 (α' x) (C' x) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨b, Finset.mem_insert_self _ _⟩)]
            congr 1
            · simp [eI, eC]
            · exact (Finset.prod_bij (fun (x : ↥T') _ => (⟨x.1, Finset.mem_insert_of_mem x.2⟩ : ↥(insert b T')))
                (fun x _ => Finset.mem_erase.mpr ⟨fun e => hb (by
                  have hv : x.1 = b := congrArg (Subtype.val : ↥(insert b T') → blkIdx z) e
                  exact hv ▸ x.2), Finset.mem_univ _⟩)
                (fun _ _ _ _ e => Subtype.ext (congrArg (Subtype.val : ↥(insert b T') → blkIdx z) e))
                (fun ⟨y, hy⟩ hne => ⟨⟨y, (Finset.mem_insert.mp hy).resolve_left (fun e => (Finset.mem_erase.mp hne).1 (Subtype.ext e))⟩,
                  Finset.mem_univ _, rfl⟩)
                (fun x _ => by
                  have hxb : x.1 ≠ b := fun e => hb (e ▸ x.2)
                  dsimp only [eI, eC, Equiv.coe_fn_symm_mk]
                  rw [dite_eq_right hxb, dite_eq_right hxb])).symm
          exact hps
        calc ∑ ib : I b, ∑ α' : ∀ x : ↥T', I x.1,
              (∑ C : ↥(insert b T') → Config (rectBox (fun _ => m)), h C * ∏ x, f x.1 (eI.symm (ib, α') x) (C x)) ^ 2
            = ∑ ib : I b, ∑ α' : ∀ x : ↥T', I x.1,
                (∑ C' : ↥T' → Config (rectBox (fun _ => m)),
                  (∑ Cb, h (eC.symm (Cb, C')) * f b ib Cb) * ∏ x, f x.1 (α' x) (C' x)) ^ 2 :=
              Finset.sum_congr rfl fun ib _ => Finset.sum_congr rfl fun α' _ => congrArg (· ^ 2) (hstep ib α')
          _ ≤ ∑ ib : I b, ∑ C', (∑ Cb, h (eC.symm (Cb, C')) * f b ib Cb) ^ 2 :=
              Finset.sum_le_sum fun ib _ => ih _
          _ = ∑ C', ∑ ib : I b, dotProduct (fun Cb => h (eC.symm (Cb, C'))) (f b ib) ^ 2 := Finset.sum_comm
          _ ≤ ∑ C', ∑ Cb, h (eC.symm (Cb, C')) ^ 2 :=
              Finset.sum_le_sum fun C' _ => by simpa [mass, dotProduct, sq] using hbess b _
          _ = ∑ C, h C ^ 2 := by rw [Finset.sum_comm, ← Fintype.sum_prod_type']; exact Equiv.sum_comp eC.symm (fun C => h C ^ 2)
    have hfin := hgen Finset.univ (fun C => g (fun b => C ⟨b, Finset.mem_univ b⟩))
    have hL_eq : ∑ α : ∀ b : blkIdx z, I b, (∑ C, g C * ∏ b, f b (α b) (C b)) ^ 2 =
        ∑ α : ∀ b : ↥(Finset.univ : Finset (blkIdx z)), I b.1,
          (∑ C : ↥(Finset.univ : Finset (blkIdx z)) → Config (rectBox (fun _ => m)),
            g (fun b => C ⟨b, Finset.mem_univ b⟩) * ∏ b, f b.1 (α b) (C b)) ^ 2 :=
      Fintype.sum_equiv
        { toFun := fun (α : ∀ b : blkIdx z, I b) (b : ↥(Finset.univ : Finset (blkIdx z))) => α b.1
          invFun := fun α (b : blkIdx z) => α ⟨b, Finset.mem_univ b⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        _ _ fun α => congrArg (· ^ 2) (Fintype.sum_equiv
          { toFun := fun (C : blkIdx z → Config (rectBox (fun _ => m))) (b : ↥(Finset.univ : Finset (blkIdx z))) => C b.1
            invFun := fun C (b : blkIdx z) => C ⟨b, Finset.mem_univ b⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          _ _ fun C => congrArg (g C * ·) (Fintype.prod_equiv
            { toFun := fun b : blkIdx z => (⟨b, Finset.mem_univ b⟩ : ↥(Finset.univ : Finset (blkIdx z)))
              invFun := Subtype.val
              left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ fun _ => rfl))
    have hR1 : (∑ C : ↥(Finset.univ : Finset (blkIdx z)) → Config (rectBox (fun _ => m)),
          g (fun b => C ⟨b, Finset.mem_univ b⟩) ^ 2) =
        ∑ C : blkIdx z → Config (rectBox (fun _ => m)), v (blkCfgEquiv hz hzm s C).1 ^ 2 :=
      Fintype.sum_equiv
        { toFun := fun (C : ↥(Finset.univ : Finset (blkIdx z)) → Config (rectBox (fun _ => m))) (b : blkIdx z) => C ⟨b, Finset.mem_univ b⟩
          invFun := fun C (b : ↥(Finset.univ : Finset (blkIdx z))) => C b.1
          left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ fun _ => rfl
    have hR2 : (∑ C : blkIdx z → Config (rectBox (fun _ => m)), v (blkCfgEquiv hz hzm s C).1 ^ 2) =
        ∑ A ∈ Finset.univ.filter (fun A : Config (torus l) => A ⊆ S), v A ^ 2 :=
      Finset.sum_bij (fun C _ => (blkCfgEquiv hz hzm s C).1)
        (fun C _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (blkCfgEquiv hz hzm s C).2⟩)
        (fun _ _ _ _ he => (blkCfgEquiv hz hzm s).injective (Subtype.ext he))
        (fun A hA => ⟨(blkCfgEquiv hz hzm s).symm ⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _,
          congrArg Subtype.val ((blkCfgEquiv hz hzm s).apply_symm_apply _)⟩)
        (fun _ _ => rfl)
    have hR_eq : ∑ C : ↥(Finset.univ : Finset (blkIdx z)) → Config (rectBox (fun _ => m)),
          g (fun b => C ⟨b, Finset.mem_univ b⟩) ^ 2 ≤ mass v := by
      rw [hR1, hR2]
      unfold mass dotProduct; simp_rw [← sq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    exact (hL_eq ▸ hfin).trans hR_eq
  have hre_im : ∀ α : ∀ b, I b,
      ‖cdot w (prodBlocks hz hzm s (fun b => f b (α b)))‖ ^ 2 =
      (∑ A, (w A).re * (prodBlocks hz hzm s (fun b => f b (α b)) A).re) ^ 2 +
      (∑ A, (w A).im * (prodBlocks hz hzm s (fun b => f b (α b)) A).re) ^ 2 := fun α => by
    have him0 : ∀ A, (prodBlocks hz hzm s (fun b => f b (α b)) A).im = 0 := fun A => by
      unfold prodBlocks; split_ifs
      · rw [← Complex.ofReal_prod, Complex.ofReal_im]
      · simp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (cdot w (prodBlocks hz hzm s (fun b => f b (α b)))).re =
        ∑ A, (w A).re * (prodBlocks hz hzm s (fun b => f b (α b)) A).re := by
      unfold cdot; rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun A _ => by simp [Complex.mul_re, him0 A]
    have him : (cdot w (prodBlocks hz hzm s (fun b => f b (α b)))).im =
        -∑ A, (w A).im * (prodBlocks hz hzm s (fun b => f b (α b)) A).re := by
      unfold cdot; rw [Complex.im_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun A _ => by simp [Complex.mul_im, him0 A]
    rw [hre, him]; ring
  simp_rw [hre_im, Finset.sum_add_distrib]
  have htot := add_le_add (hreal (fun A => (w A).re)) (hreal (fun A => (w A).im))
  refine htot.trans_eq ?_
  unfold mass dotProduct cnormSq; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- Energy bound for `prodBlocks` via iterated `CanonicalLower.tensor_energy`! -/
lemma prodBlocks_energy {l m z : ℕ} (hz : 0 < z) (hmlt : m < l + 3) (hzm : z * m ≤ l + 3)
    (s : Fin z × Fin z → ZMod (l + 3))
    (k : blkIdx z → ℕ) (f : blkIdx z → Config (rectBox (fun _ => m)) → ℝ)
    (htop : ∀ b, Top (k b) (f b)) {t : ℝ} (ht : 0 ≤ t) :
    t * hFormC (prodBlocks hz hzm s f) ≤
      (∑ b : blkIdx z, form (rectBox (fun _ => m)) (deficitWall (rectBox (fun _ => m))) t 0 (f b) *
        ∏ b' ∈ Finset.univ.erase b, mass (f b')) := by
  let B := rectBox (fun _ => m)
  let G := torus l
  let φ := prodBlocks hz hzm s f
  let fr : Config G → ℝ := fun A => (φ A).re
  have hreal_en : t * hFormC φ = form G (deficitWall G) t 0 fr := by
    have hwall0 : deficitWall G = 0 := torus_wall l
    rw [hwall0]; unfold hFormC form
    simp only [Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    rw [show t / 4 = t * (1 / 4) by ring, mul_assoc]
    refine congrArg (t * ·) (congrArg ((1 / 4 : ℝ) * ·) ?_)
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun A _ => ?_
    have him0 : ∀ A', (φ A').im = 0 := fun A' => by
      dsimp [φ, prodBlocks]; split_ifs
      · rw [← Complex.ofReal_prod, Complex.ofReal_im]
      · simp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      him0, him0, sub_self, mul_zero, add_zero, sq]
  rw [hreal_en]
  -- Define a sub-board for any `T : Finset (blkIdx z)` and induct using `tensor_energy`!
  let subSites : Finset (blkIdx z) → Finset (X (torus l)) :=
    fun T => T.biUnion fun b => Finset.univ.image (blkOff l m z s b)
  let subBoard : (T : Finset (blkIdx z)) → Board := fun T =>
    { site := ↥(subSites T)
      finite := inferInstance
      dec := inferInstance
      size := (subSites T).card
      count := Fintype.card_coe _
      neighbor := fun ⟨⟨x, hx⟩, i⟩ =>
        if h : tip (l := G) (x, i) ∈ subSites T then ⟨tip (l := G) (x, i), h⟩ else ⟨x, hx⟩ }
  let subFun : (T : Finset (blkIdx z)) → Config (subBoard T) → ℝ := fun T A =>
    ∏ b : T, f b.1 (Finset.univ.filter fun a =>
      ∃ h : blkOff l m z s b.1 a ∈ subSites T, (⟨blkOff l m z s b.1 a, h⟩ : X (subBoard T)) ∈ A)
  have hsub_top : ∀ T : Finset (blkIdx z), Top (∑ b ∈ T, k b) (subFun T) := fun T => by
    constructor
    · intro A hA
      have hcard : A.card = ∑ b : T, (Finset.univ.filter fun a =>
          ∃ h : blkOff l m z s b.1 a ∈ subSites T, (⟨blkOff l m z s b.1 a, h⟩ : X (subBoard T)) ∈ A).card := by
        have hbi : A = (Finset.univ.filter fun p : T × X (rectBox (fun _ => m)) =>
            ∃ h : blkOff l m z s p.1.1 p.2 ∈ subSites T,
              (⟨blkOff l m z s p.1.1 p.2, h⟩ : X (subBoard T)) ∈ A).image
            (fun p => ⟨blkOff l m z s p.1.1 p.2,
              Finset.mem_biUnion.mpr ⟨p.1.1, p.1.2, Finset.mem_image_of_mem _ (Finset.mem_univ p.2)⟩⟩) := by
          ext ⟨x, hx⟩; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hxa; obtain ⟨b, hbT, hbx⟩ := Finset.mem_biUnion.mp hx
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hbx
            exact ⟨(⟨b, hbT⟩, a), ⟨hx, hxa⟩, rfl⟩
          · rintro ⟨⟨⟨b, _⟩, a⟩, ⟨_, hxa⟩, he⟩; cases he; exact hxa
        calc A.card
            = ((Finset.univ.filter fun p : T × X (rectBox (fun _ => m)) =>
                ∃ h : blkOff l m z s p.1.1 p.2 ∈ subSites T,
                  (⟨blkOff l m z s p.1.1 p.2, h⟩ : X (subBoard T)) ∈ A).image
                (fun p => ⟨blkOff l m z s p.1.1 p.2,
                  Finset.mem_biUnion.mpr ⟨p.1.1, p.1.2, Finset.mem_image_of_mem _ (Finset.mem_univ p.2)⟩⟩)).card :=
                congrArg Finset.card hbi
          _ = (Finset.univ.filter fun p : T × X (rectBox (fun _ => m)) =>
                ∃ h : blkOff l m z s p.1.1 p.2 ∈ subSites T,
                  (⟨blkOff l m z s p.1.1 p.2, h⟩ : X (subBoard T)) ∈ A).card :=
                Finset.card_image_of_injective _ (fun ⟨⟨b1, _⟩, a1⟩ ⟨⟨b2, _⟩, a2⟩ he => by
                  have h' : blkOff l m z s b1 a1 = blkOff l m z s b2 a2 := congrArg Subtype.val he
                  have := Prod.mk.inj (blkOff_injective hz hzm s h')
                  exact Prod.ext (Subtype.ext this.1) this.2)
          _ = _ := by simp_rw [Finset.card_filter, Fintype.sum_prod_type]
      by_contra hne
      have hall : ∀ b : T, (Finset.univ.filter fun a =>
          ∃ h : blkOff l m z s b.1 a ∈ subSites T,
            (⟨blkOff l m z s b.1 a, h⟩ : X (subBoard T)) ∈ A).card = k b.1 := fun b => by
        by_contra hcb; apply hne
        exact Finset.prod_eq_zero (Finset.mem_univ b) ((htop b.1).1 _ hcb)
      exact hA (hcard.trans ((Finset.sum_congr rfl fun b _ => hall b).trans (Finset.sum_coe_sort T k)))
    · intro A
      let pull := fun (b : T) => Finset.univ.filter fun a : X (rectBox (fun _ => m)) =>
        ∃ h : blkOff l m z s b.1 a ∈ subSites T, (⟨blkOff l m z s b.1 a, h⟩ : X (subBoard T)) ∈ A
      have hre : ∑ x : X (subBoard T), (if x ∈ A then (0 : ℝ) else subFun T (insert x A)) =
          ∑ b : T, (∏ b' ∈ Finset.univ.erase b, f b'.1 (pull b')) *
            ∑ a : X (rectBox (fun _ => m)), if a ∈ pull b then 0 else f b.1 (insert a (pull b)) := by
        rw [← Fintype.sum_equiv (Equiv.ofBijective
            (fun p : T × X (rectBox (fun _ => m)) => (⟨blkOff l m z s p.1.1 p.2,
              Finset.mem_biUnion.mpr ⟨p.1.1, p.1.2, Finset.mem_image_of_mem _ (Finset.mem_univ p.2)⟩⟩ : X (subBoard T)))
            ⟨fun ⟨⟨b1, _⟩, a1⟩ ⟨⟨b2, _⟩, a2⟩ he => by
              have h' : blkOff l m z s b1 a1 = blkOff l m z s b2 a2 := congrArg Subtype.val he
              have := Prod.mk.inj (blkOff_injective hz hzm s h')
              exact Prod.ext (Subtype.ext this.1) this.2,
             fun ⟨x, hx⟩ => by
              obtain ⟨b, hbT, hbx⟩ := Finset.mem_biUnion.mp hx
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hbx
              exact ⟨(⟨b, hbT⟩, a), rfl⟩⟩) _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        have hmem : (⟨blkOff l m z s b.1 a, Finset.mem_biUnion.mpr ⟨b.1, b.2, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩⟩ : X (subBoard T)) ∈ A ↔
            a ∈ pull b :=
          ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, h⟩⟩,
           fun h => by obtain ⟨_, _, h'⟩ := Finset.mem_filter.mp h; exact h'⟩
        by_cases ha : a ∈ pull b
        · change (if (⟨blkOff l m z s b.1 a, Finset.mem_biUnion.mpr ⟨b.1, b.2, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩⟩ : X (subBoard T)) ∈ A then (0 : ℝ) else _) = _
          rw [ite_eq_left (hmem.mpr ha), ite_eq_left ha, mul_zero]
        · change (if (⟨blkOff l m z s b.1 a, Finset.mem_biUnion.mpr ⟨b.1, b.2, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩⟩ : X (subBoard T)) ∈ A then (0 : ℝ) else subFun T (insert ⟨blkOff l m z s b.1 a, Finset.mem_biUnion.mpr ⟨b.1, b.2, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩⟩ A)) = _
          rw [ite_eq_right (mt hmem.mp ha), ite_eq_right ha]; dsimp only [subFun]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), mul_comm]; congr 1
          · refine Finset.prod_congr rfl fun b' hb' => congrArg (f b'.1) (by
              ext c; simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hc, hh⟩; rcases hh with he | hh
                · have hne_b : b'.1 ≠ b.1 := fun e => (Finset.mem_erase.mp hb').1 (Subtype.ext e)
                  exact absurd (Prod.mk.inj (blkOff_injective hz hzm s (show blkOff l m z s b'.1 c = blkOff l m z s b.1 a from congrArg Subtype.val he))).1 hne_b
                · exact ⟨hc, hh⟩
              · rintro ⟨hc, hh⟩; exact ⟨hc, Or.inr hh⟩)
          · refine congrArg (f b.1) (by
              ext c; simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hc, hh⟩; rcases hh with he | hh
                · left; exact (Prod.mk.inj (blkOff_injective hz hzm s (show blkOff l m z s b.1 c = blkOff l m z s b.1 a from congrArg Subtype.val he))).2
                · right; exact ⟨hc, hh⟩
              · rintro (rfl | ⟨hc, hh⟩)
                · exact ⟨Finset.mem_biUnion.mpr ⟨b.1, b.2, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, Or.inl rfl⟩
                · exact ⟨hc, Or.inr hh⟩)
      rw [hre]; exact Finset.sum_eq_zero fun b _ => by rw [(htop b.1).2 (pull b), mul_zero]
  have hsub_mass : ∀ T : Finset (blkIdx z), mass (subFun T) = ∏ b ∈ T, mass (f b) := fun T => by
    let eT : (T → Config B) ≃ Config (subBoard T) :=
      { toFun := fun C => Finset.univ.biUnion fun b : T => (C b).image fun a =>
          ⟨blkOff l m z s b.1 a, Finset.mem_biUnion.mpr ⟨b.1, b.2, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩⟩
        invFun := fun A b => Finset.univ.filter fun a =>
          ∃ h : blkOff l m z s b.1 a ∈ subSites T, (⟨blkOff l m z s b.1 a, h⟩ : X (subBoard T)) ∈ A
        left_inv := fun C => funext fun b => by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨_, b', c, hc, he⟩
            have h' := Prod.mk.inj (blkOff_injective hz hzm s (show blkOff l m z s b'.1 c = blkOff l m z s b.1 a from congrArg Subtype.val he))
            have hbb : b' = b := Subtype.ext h'.1
            subst hbb; rw [← h'.2]; exact hc
          · intro ha; exact ⟨Finset.mem_biUnion.mpr ⟨b.1, b.2, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩, b, a, ha, rfl⟩
        right_inv := fun A => by
          ext ⟨x, hx⟩; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨b, a, ⟨_, ha⟩, he⟩; cases he; exact ha
          · intro hxa; obtain ⟨b, hbT, hbx⟩ := Finset.mem_biUnion.mp hx
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hbx
            exact ⟨⟨b, hbT⟩, a, ⟨hx, hxa⟩, rfl⟩ }
    unfold mass dotProduct; rw [← Equiv.sum_comp eT]
    have hev : ∀ C : T → Config B, subFun T (eT C) * subFun T (eT C) = ∏ b : T, f b.1 (C b) * f b.1 (C b) :=
      fun C => by
        dsimp only [subFun]; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun b _ => by
          have hi : (Finset.univ.filter fun a =>
              ∃ h : blkOff l m z s b.1 a ∈ subSites T, (⟨blkOff l m z s b.1 a, h⟩ : X (subBoard T)) ∈ eT C) = C b :=
            congr_fun (eT.left_inv C) b
          rw [hi]
    exact (Finset.sum_congr rfl fun C _ => hev C).trans (by
      rw [← Fintype.prod_sum (fun (b : T) (A : Config B) => f b.1 A * f b.1 A), ← Finset.prod_coe_sort T])
  have htip_sub : ∀ (T : Finset (blkIdx z)) (x : X (subBoard T)) (i : Fin 3),
      (tip (l := subBoard T) (x, i)).1 =
        if tip (l := G) (x.1, i) ∈ subSites T then tip (l := G) (x.1, i) else x.1 := fun T x i => by
    by_cases h : tip (l := G) (x.1, i) ∈ subSites T
    · change (if h' : tip (l := G) (x.1, i) ∈ subSites T then (⟨tip (l := G) (x.1, i), h'⟩ : X (subBoard T)) else x).1 = _
      rw [dite_eq_left h, ite_eq_left h]
    · change (if h' : tip (l := G) (x.1, i) ∈ subSites T then (⟨tip (l := G) (x.1, i), h'⟩ : X (subBoard T)) else x).1 = _
      rw [dite_eq_right h, ite_eq_right h]
  have htip_ne_self : ∀ (x : X G) (i : Fin 3), tip (l := G) (x, i) ≠ x := fun x i he => by
    have h1 := congr_fun he i
    change x i + (if i = i then 1 else 0) = x i at h1
    simp only [ite_true] at h1
    have h10 : (1 : ZMod (l + 3)) = 0 := by linear_combination h1
    have hv := congrArg ZMod.val h10
    rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 1 < l + 3)] at hv
    exact Nat.one_ne_zero hv
  have hsub_en : ∀ T : Finset (blkIdx z),
      form (subBoard T) (deficitWall (subBoard T)) t 0 (subFun T) ≤
        ∑ b ∈ T, form B (deficitWall B) t 0 (f b) * ∏ b' ∈ T.erase b, mass (f b') := by
    intro T; induction T using Finset.induction_on with
    | empty =>
      have : ∀ A : Config (subBoard ∅), A = ∅ := fun A => by
        ext ⟨x, hx⟩; exact (by simp [subSites] at hx : False).elim
      have hcard0 : ∀ A : Config (subBoard ∅), A.card = 0 := fun A => by rw [this A]; simp
      have hsum0 : ∀ e : E (subBoard ∅), False := fun ⟨⟨_, hx⟩, _⟩ => by simp [subSites] at hx
      unfold form deficitWall
      have h1 : (∑ A : Config (subBoard ∅), (0 * (A.card : ℝ) + t * (3 * (A.card : ℝ) - ∑ e : E (subBoard ∅), ends e A)) * subFun ∅ A ^ 2) = 0 :=
        Finset.sum_eq_zero fun A _ => by simp [hcard0 A, show ∑ e : E (subBoard ∅), ends e A = 0 from Finset.sum_eq_zero fun e _ => (hsum0 e).elim]
      have h2 : t / 4 * ∑ e : E (subBoard ∅), ∑ A : Config (subBoard ∅), (subFun ∅ (exchange e A) - subFun ∅ A) ^ 2 = 0 :=
        mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ => (hsum0 e).elim)
      simp only [h1, h2, add_zero, Finset.sum_empty, le_rfl]
    | @insert b T' hb ih =>
      let eSplit : X B ⊕ X (subBoard T') ≃ X (subBoard (insert b T')) :=
        Equiv.ofBijective
          (fun u => match u with
            | .inl a => ⟨blkOff l m z s b a, Finset.mem_biUnion.mpr ⟨b, Finset.mem_insert_self _ _, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩⟩
            | .inr x => ⟨x.1, by
                obtain ⟨b', hb', hbx⟩ := Finset.mem_biUnion.mp x.2
                exact Finset.mem_biUnion.mpr ⟨b', Finset.mem_insert_of_mem hb', hbx⟩⟩)
          ⟨fun u1 u2 he => by
            cases u1 with
            | inl a1 => cases u2 with
              | inl a2 =>
                have h' : blkOff l m z s b a1 = blkOff l m z s b a2 :=
                  (show blkOff l m z s b a1 = blkOff l m z s b a2 from congrArg Subtype.val he)
                exact congrArg Sum.inl (Prod.mk.inj (blkOff_injective hz hzm s h')).2
              | inr x2 =>
                obtain ⟨b', hb', hbx⟩ := Finset.mem_biUnion.mp x2.2
                obtain ⟨a2, _, ha2⟩ := Finset.mem_image.mp hbx
                have he' : blkOff l m z s b a1 = blkOff l m z s b' a2 :=
                  (show blkOff l m z s b a1 = x2.1 from congrArg Subtype.val he).trans ha2.symm
                exact absurd ((Prod.mk.inj (blkOff_injective hz hzm s he')).1 ▸ hb') hb
            | inr x1 => cases u2 with
              | inl a2 =>
                obtain ⟨b', hb', hbx⟩ := Finset.mem_biUnion.mp x1.2
                obtain ⟨a1, _, ha1⟩ := Finset.mem_image.mp hbx
                have he' : blkOff l m z s b' a1 = blkOff l m z s b a2 :=
                  ha1.trans (show x1.1 = blkOff l m z s b a2 from congrArg Subtype.val he)
                exact absurd ((Prod.mk.inj (blkOff_injective hz hzm s he')).1 ▸ hb') hb
              | inr x2 => exact congrArg Sum.inr (Subtype.ext (congrArg (Subtype.val : X (subBoard (insert b T')) → X G) he)),
           fun ⟨x, hx⟩ => by
            obtain ⟨b', hb', hbx⟩ := Finset.mem_biUnion.mp hx
            rcases Finset.mem_insert.mp hb' with rfl | hbT
            · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hbx; exact ⟨.inl a, rfl⟩
            · exact ⟨.inr ⟨x, Finset.mem_biUnion.mpr ⟨b', hbT, hbx⟩⟩, rfl⟩⟩
      have heL : ∀ a : X B, (eSplit (.inl a)).1 = blkOff l m z s b a := fun _ => rfl
      have heR : ∀ x : X (subBoard T'), (eSplit (.inr x)).1 = x.1 := fun _ => rfl
      have hfitL : Fits B (subBoard (insert b T')) (k b) (fun a => eSplit (.inl a)) := by
        have hfb := blkOff_fits' (k := k b) hmlt s b
        constructor
        · intro ⟨a, i⟩; rcases hfb.1 (a, i) with hl | hr
          · left; exact hl
          · right; apply Subtype.ext
            rw [heL, htip_sub, heL]
            have hmem : tip (l := G) (blkOff l m z s b a, i) ∈ subSites (insert b T') := by
              rw [← hr]; exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_insert_self _ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
            rw [ite_eq_left hmem]; exact hr
        · right; intro a i hloop
          by_cases hmem : tip (l := G) (blkOff l m z s b a, i) ∈ subSites (insert b T')
          · right; rintro ⟨c, hc⟩
            have hc' : blkOff l m z s b c = tip (l := G) (blkOff l m z s b a, i) := by
              have := congrArg Subtype.val hc; rw [heL, htip_sub, heL] at this
              rwa [ite_eq_left hmem] at this
            have hne : tip (l := G) (blkOff l m z s b a, i) ≠ blkOff l m z s b a := htip_ne_self _ _
            have hlast : (a i).val + 1 = m := by
              by_contra hne'
              have hlt : (a i).val + 1 < m := by have := (a i).isLt; dsimp at this; omega
              change a = Function.update (β := fun _ => Fin m) a i (nextSite (a i)) at hloop
              have hns : nextSite (a i) = ⟨(a i).val + 1, hlt⟩ := by unfold nextSite; exact dite_eq_left hlt
              rw [hns] at hloop
              have := congrArg Fin.val (congr_fun hloop i)
              rw [Function.update_self (β := fun _ => Fin m) i ⟨(a i).val + 1, hlt⟩ a] at this
              dsimp at this; omega
            have hci := congr_fun hc' i
            change blkOff l m z s b c i = blkOff l m z s b a i + (if i = i then 1 else 0) at hci
            simp only [ite_true] at hci
            have hdiff : ((c i).val : ZMod (l + 3)) = ((a i).val : ZMod (l + 3)) + 1 := by
              fin_cases i
              · change ((c 0).val : ZMod (l + 3)) = ((a 0).val : ZMod (l + 3)) + 1
                simp only [blkOff, Fin.zero_eta, ite_true, Nat.cast_add] at hci
                linear_combination hci
              · change ((c 1).val : ZMod (l + 3)) = ((a 1).val : ZMod (l + 3)) + 1
                simp only [blkOff, Fin.mk_one, ite_false, ite_true, one_ne_zero, Nat.cast_add] at hci
                linear_combination hci
              · change ((c 2).val : ZMod (l + 3)) = ((a 2).val : ZMod (l + 3)) + 1
                simp only [blkOff, Fin.reduceFinMk, ite_false, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, Nat.cast_add] at hci
                linear_combination hci
            have hval := congrArg ZMod.val hdiff
            rw [ZMod.val_natCast_of_lt (lt_trans (c i).isLt hmlt),
                show ((a i).val : ZMod (l + 3)) + 1 = (((a i).val + 1 : ℕ) : ZMod (l + 3)) by push_cast; rfl,
                ZMod.val_natCast_of_lt (by omega)] at hval
            have hci_lt : (c i).val < m := (c i).isLt; omega
          · left; apply Subtype.ext; rw [htip_sub, heL, ite_eq_right hmem]
      have hfitR : Fits (subBoard T') (subBoard (insert b T')) (∑ b' ∈ T', k b') (fun x => eSplit (.inr x)) := by
        constructor
        · intro ⟨⟨x, hx⟩, i⟩
          by_cases h1 : tip (l := G) (x, i) ∈ subSites T'
          · right; apply Subtype.ext
            have h2 : tip (l := G) (x, i) ∈ subSites (insert b T') := by
              obtain ⟨b', hb', hbx⟩ := Finset.mem_biUnion.mp h1
              exact Finset.mem_biUnion.mpr ⟨b', Finset.mem_insert_of_mem hb', hbx⟩
            have hx2 : x ∈ subSites (insert b T') := by
              obtain ⟨b', hb', hbx⟩ := Finset.mem_biUnion.mp hx
              exact Finset.mem_biUnion.mpr ⟨b', Finset.mem_insert_of_mem hb', hbx⟩
            change (tip (l := subBoard T') (⟨x, hx⟩, i)).1 = (tip (l := subBoard (insert b T')) (⟨x, hx2⟩, i)).1
            rw [htip_sub, htip_sub, ite_eq_left h1, ite_eq_left h2]
          · left; apply Subtype.ext; rw [htip_sub, ite_eq_right h1]
        · right; intro ⟨x, hx⟩ i hloop
          have h1 : tip (l := G) (x, i) ∉ subSites T' := fun ht => by
            have := congrArg Subtype.val hloop; rw [htip_sub, ite_eq_left ht] at this
            exact htip_ne_self x i this.symm
          by_cases h2 : tip (l := G) (x, i) ∈ subSites (insert b T')
          · right; rintro ⟨⟨y, hy⟩, hye⟩
            have := congrArg Subtype.val hye; rw [heR, htip_sub, heR, ite_eq_left h2] at this
            exact h1 (this ▸ hy)
          · left; apply Subtype.ext; rw [htip_sub, heR, ite_eq_right h2]
      have hten_eq : subFun (insert b T') = tensor eSplit (f b) (subFun T') := by
        funext A; obtain ⟨⟨Ab, AT⟩, rfl⟩ := (joinCfg eSplit).surjective A
        rw [tensor_eval]; dsimp only [subFun]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨b, Finset.mem_insert_self _ _⟩)]
        congr 1
        · refine congrArg (f b) (by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hm' : blkOff l m z s b a ∈ subSites (insert b T') :=
              Finset.mem_biUnion.mpr ⟨b, Finset.mem_insert_self _ _, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
            exact ⟨fun ⟨_, ha⟩ => (join_left eSplit Ab AT a).mp ha,
                   fun ha => ⟨hm', (join_left eSplit Ab AT a).mpr ha⟩⟩)
        · refine (Finset.prod_bij (fun (x : ↥T') _ => (⟨x.1, Finset.mem_insert_of_mem x.2⟩ : ↥(insert b T')))
            (fun x _ => Finset.mem_erase.mpr ⟨fun e => hb (by
              have hv : x.1 = b := congrArg (Subtype.val : ↥(insert b T') → blkIdx z) e
              exact hv ▸ x.2), Finset.mem_univ _⟩)
            (fun _ _ _ _ e => Subtype.ext (congrArg (Subtype.val : ↥(insert b T') → blkIdx z) e))
            (fun ⟨y, hy⟩ hne => ⟨⟨y, (Finset.mem_insert.mp hy).resolve_left (fun e => (Finset.mem_erase.mp hne).1 (Subtype.ext e))⟩, Finset.mem_univ _, rfl⟩)
            (fun x _ => congrArg (f x.1) (by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨hx, ha⟩ => ⟨Finset.mem_biUnion.mpr ⟨x.1, Finset.mem_insert_of_mem x.2, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩,
                                      (join_right eSplit Ab AT ⟨blkOff l m z s x.1 a, hx⟩).mpr ha⟩,
                     fun ⟨_, ha⟩ =>
                       have hx : blkOff l m z s x.1 a ∈ subSites T' :=
                         Finset.mem_biUnion.mpr ⟨x.1, x.2, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
                       ⟨hx, (join_right eSplit Ab AT ⟨blkOff l m z s x.1 a, hx⟩).mp ha⟩⟩))).symm
      rw [hten_eq]
      refine (tensor_energy eSplit hfitL hfitR (htop b) (hsub_top T') ht).trans ?_
      rw [hsub_mass T', Finset.sum_insert hb, Finset.erase_insert hb]
      have htail : form (subBoard T') (deficitWall (subBoard T')) t 0 (subFun T') * mass (f b) ≤
          ∑ b' ∈ T', form B (deficitWall B) t 0 (f b') * ∏ b'' ∈ (insert b T').erase b', mass (f b'') := by
        calc _ ≤ (∑ b' ∈ T', form B (deficitWall B) t 0 (f b') * ∏ b'' ∈ T'.erase b', mass (f b'')) * mass (f b) :=
              mul_le_mul_of_nonneg_right ih (mass_nn _)
          _ = _ := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b' hb' => ?_
              have hne : b' ≠ b := fun e => hb (e ▸ hb')
              rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [hb]), mul_assoc, mul_comm (mass (f b))]
      linarith only [htail]
  -- Embed `subBoard Finset.univ` into `torus l` via `pad_embed`-style `fixed_split`!
  let hfull : form (subBoard Finset.univ) (deficitWall (subBoard Finset.univ)) t 0 (subFun Finset.univ) ≤
      ∑ b : blkIdx z, form B (deficitWall B) t 0 (f b) * ∏ b' ∈ Finset.univ.erase b, mass (f b') :=
    hsub_en Finset.univ
  have hpad : form G (deficitWall G) t 0 fr ≤
      form (subBoard Finset.univ) (deficitWall (subBoard Finset.univ)) t 0 (subFun Finset.univ) := by
    let Y := ↥(((subSites Finset.univ : Finset (X (torus l))) : Set (X (torus l)))ᶜ)
    let CBoard : Board := ⟨Y, inferInstance, inferInstance, Fintype.card Y, rfl, fun e => e.1⟩
    let ePad : X (subBoard Finset.univ) ⊕ X CBoard ≃ X G :=
      { toFun := fun u => match u with | .inl x => x.1 | .inr y => y.1
        invFun := fun x => if hx : x ∈ subSites Finset.univ then .inl ⟨x, hx⟩ else .inr ⟨x, hx⟩
        left_inv := fun u => by cases u with
          | inl x => simp [x.2]
          | inr y => simp [show y.1 ∉ subSites Finset.univ from y.2]
        right_inv := fun x => by by_cases hx : x ∈ subSites Finset.univ <;> simp [hx] }
    have hfitL_pad : Fits (subBoard Finset.univ) G (∑ b : blkIdx z, k b) (fun x => ePad (.inl x)) := by
      constructor
      · intro ⟨⟨x, hx⟩, i⟩
        by_cases h1 : tip (l := G) (x, i) ∈ subSites Finset.univ
        · right; change (tip (l := subBoard Finset.univ) (⟨x, hx⟩, i)).1 = tip (l := G) (x, i)
          rw [htip_sub, ite_eq_left h1]
        · left; apply Subtype.ext; rw [htip_sub, ite_eq_right h1]
      · right; intro ⟨x, hx⟩ i hloop; right; rintro ⟨⟨y, hy⟩, hye⟩
        have h1 : tip (l := G) (x, i) ∉ subSites Finset.univ := fun ht => by
          have := congrArg Subtype.val hloop; rw [htip_sub, ite_eq_left ht] at this
          exact htip_ne_self x i this.symm
        exact h1 (hye ▸ hy)
    have hfitR_pad : Fits CBoard G 0 (fun y => ePad (.inr y)) := ⟨fun _ => Or.inl rfl, Or.inl rfl⟩
    let vac : Config CBoard → ℝ := fun A => if A = ∅ then 1 else 0
    have hvac_top : Top (G := CBoard) 0 vac := by
      constructor
      · intro A hA; dsimp [vac]; exact ite_eq_right (fun h => hA (by simp [h]))
      · intro A; exact Finset.sum_eq_zero fun x _ => by
          by_cases hx : x ∈ A <;> simp [hx, vac]
    have hvac_mass : mass vac = 1 := by
      unfold mass dotProduct; rw [Finset.sum_eq_single ∅ (fun A _ hne => by simp [vac, hne]) (by simp)]
      simp [vac]
    have hvac_form : form CBoard (deficitWall CBoard) t 0 vac = 0 := by
      have hconst : ∀ e : E CBoard, ∀ A : Config CBoard, exchange e A = A := fun e A => by
        ext z; change z ∈ A.image (Equiv.swap e.1 e.1) ↔ z ∈ A; simp [Equiv.swap_self]
      have hend0 : ∀ (e : E CBoard) (A : Config CBoard), ends e A = 0 := fun e A => by
        unfold ends; simp [tip, CBoard]
      unfold form deficitWall
      refine (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun A _ => mul_nonneg (by by_cases hA : A = ∅ <;> simp [hA, hend0]; positivity) (sq_nonneg _))
        (mul_nonneg (div_nonneg ht (by norm_num)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))).mpr ⟨?_, ?_⟩
      · exact Finset.sum_eq_zero fun A _ => by by_cases hA : A = ∅ <;> simp [hA, hend0, vac]
      · exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun A _ => by rw [hconst e A, sub_self, zero_pow (by decide)])
    have hfr_eq : fr = tensor ePad (subFun Finset.univ) vac := by
      funext A; obtain ⟨⟨As, Ac⟩, rfl⟩ := (joinCfg ePad).surjective A
      rw [tensor_eval]; dsimp [vac, fr, φ, prodBlocks]
      set S := Finset.univ.image (fun p : blkIdx z × X (rectBox (fun _ => m)) => blkOff l m z s p.1 p.2)
      have hS_eq : S = subSites Finset.univ := by
        ext x; simp [S, subSites]
      have hsub_iff : joinCfg ePad (As, Ac) ⊆ S ↔ Ac = ∅ := by
        rw [hS_eq]; constructor
        · intro h; ext y; simp only [Finset.notMem_empty, iff_false]; intro hy
          have hmem : ePad (.inr y) ∈ joinCfg ePad (As, Ac) := by simp [joinCfg, hy]
          exact y.2 (h hmem)
        · rintro rfl x hx
          obtain ⟨u, rfl⟩ := ePad.surjective x
          cases u with
          | inl a => exact a.2
          | inr y => exact absurd ((join_right ePad As ∅ y).mp hx) (Finset.notMem_empty y)
      by_cases hAc : Ac = ∅
      · subst hAc; simp only [ite_true, mul_one, hsub_iff.mpr rfl]
        rw [← Complex.ofReal_prod, Complex.ofReal_re]
        dsimp only [subFun]
        refine Finset.prod_bij (fun b _ => (⟨b, Finset.mem_univ b⟩ : ↥(Finset.univ : Finset (blkIdx z))))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ he => congrArg Subtype.val he)
          (fun b _ => ⟨b.1, Finset.mem_univ _, rfl⟩) (fun b _ => congrArg (f b) ?_)
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hm' : blkOff l m z s b a ∈ subSites Finset.univ :=
          Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
        constructor
        · intro ha; exact ⟨hm', by
            have : ePad (.inl ⟨blkOff l m z s b a, hm'⟩) ∈ joinCfg ePad (As, ∅) := ha
            exact (join_left ePad As ∅ _).mp this⟩
        · rintro ⟨_, ha⟩; exact (join_left ePad As ∅ _).mpr ha
      · simp only [hAc, ite_false, mul_zero, show ¬(joinCfg ePad (As, Ac) ⊆ S) from mt hsub_iff.mp hAc,
          Complex.zero_re]
    rw [hfr_eq]
    refine (tensor_energy ePad hfitL_pad hfitR_pad (hsub_top Finset.univ) hvac_top ht).trans_eq ?_
    rw [hvac_mass, hvac_form]; ring
  exact hpad.trans hfull


end LowerA

end FerroHelix
