import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.EquivCarrier

/-!
# Alexander-Whitney diagonal lifts and Koszul-signed homotopies

Part 2b of Wave-1 Module 4 for `BlagojevicCompositePartLowerBounds`:
- `liftMap`, `liftHomotopy`, `tensorHomotopyRight`,
- `liftMap_equiv`, `liftHomotopy_equiv`, `tensorHomotopyRight_equiv`,
- `liftMap_comp_right`, `liftHomotopy_comp_right`,
- `liftMap_trivial_right`, `liftMap_factor_aug`,
- `liftMap_comm_diff`, `liftHomotopy_eq_zero`, `liftHomotopy_eq`, `tensorHomotopyRight_eq`.
-/

noncomputable section
open scoped BigOperators Classical

namespace BlagojevicTverberg

/-! ### Bar-tuple face/front/back identities and Alexander-Whitney bar cancellation -/

private lemma barFace_barFront_le {G : Type*} {r b a : ℕ} (h : r + b = a)
    (i : Fin (a + 2)) (hi : i.val ≤ r) (t : BarTuple G (a + 1)) :
    barFront r (by omega) (barFace i t) =
      barFace ⟨i.val, by omega⟩ (barFront (r + 1) (by omega) t) := by
  funext k; simp only [barFront, barFace, faceTuple, Function.comp_apply]; apply congrArg t; ext
  by_cases hlt : k.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hlt]),
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hlt])]; simp
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega),
      Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp

private lemma barFace_barBack_le {G : Type*} {r b a : ℕ} (h : r + b = a)
    (i : Fin (a + 2)) (hi : i.val ≤ r) (t : BarTuple G (a + 1)) :
    barBack r b h (barFace i t) = barBack (r + 1) b (by omega) t := by
  funext k; simp only [barBack, barFace, faceTuple, Function.comp_apply]; apply congrArg t; ext
  rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp; omega

private lemma barFace_barFront_gt {G : Type*} {r b a : ℕ} (h : r + b = a)
    (i : Fin (a + 2)) (hi : r < i.val) (t : BarTuple G (a + 1)) :
    barFront r (by omega) (barFace i t) = barFront r (by omega) t := by
  funext k; simp only [barFront, barFace, faceTuple, Function.comp_apply]; apply congrArg t; ext
  rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]; simp

private lemma barFace_barBack_gt {G : Type*} {r b a : ℕ} (h : r + b = a)
    (i : Fin (a + 2)) (hi : r < i.val) (t : BarTuple G (a + 1)) :
    barBack r b h (barFace i t) =
      barFace ⟨i.val - r, by omega⟩ (barBack r (b + 1) (by omega) t) := by
  funext k; simp only [barBack, barFace, faceTuple, Function.comp_apply]; apply congrArg t; ext
  by_cases hlt : r + k.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hlt]),
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]; simp
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega),
      Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp; omega

private lemma barFace_last_barFront {G : Type*} {r a : ℕ} (h : r + 1 ≤ a) (t : BarTuple G a) :
    barFace (Fin.last (r + 1)) (barFront (r + 1) h t) = barFront r (by omega) t := by
  funext k; simp [barFace, faceTuple, barFront, Fin.succAbove_last]

private lemma barFace_zero_barBack {G : Type*} {r b a : ℕ} (h : r + (b + 1) = a) (t : BarTuple G a) :
    barFace 0 (barBack r (b + 1) h t) = barBack (r + 1) b (by omega) t := by
  funext k; simp only [barFace, faceTuple, barBack, Function.comp_apply]
  exact congrArg t (Fin.ext (by simp; omega))

private lemma aw_bar_sum_identity {p : ℕ} {G M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (a : ℕ) (t : BarTuple G (a + 1))
    (B : ∀ r : Fin (a + 1), BarTuple G r.val → BarTuple G (a - r.val) → M) :
    (∑ r : Fin (a + 1), ∑ i : Fin (r.val + 2),
      ((-1 : ZMod p) ^ i.val) •
        B r (barFace i (barFront (r.val + 1) (by omega) t))
          (barBack (r.val + 1) (a - r.val) (by omega) t)) +
    (∑ r : Fin (a + 1), ∑ j : Fin (a - r.val + 2),
      ((-1 : ZMod p) ^ r.val * (-1 : ZMod p) ^ j.val) •
        B r (barFront r.val (by omega) t)
          (barFace j (barBack r.val (a - r.val + 1) (by omega) t))) =
    ∑ i : Fin (a + 2), ∑ r : Fin (a + 1),
      ((-1 : ZMod p) ^ i.val) •
        B r (barFront r.val (by omega) (barFace i t))
          (barBack r.val (a - r.val) (by omega) (barFace i t)) := by
  rw [← Finset.sum_add_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hs1 :
      (∑ i : Fin (r.val + 2), ((-1 : ZMod p) ^ i.val) •
        B r (barFace i (barFront (r.val + 1) (by omega) t))
          (barBack (r.val + 1) (a - r.val) (by omega) t)) =
      (∑ i : Fin (r.val + 1), ((-1 : ZMod p) ^ i.val) •
        B r (barFace i.castSucc (barFront (r.val + 1) (by omega) t))
          (barBack (r.val + 1) (a - r.val) (by omega) t)) +
      ((-1 : ZMod p) ^ (r.val + 1)) •
        B r (barFront r.val (by omega) t) (barBack (r.val + 1) (a - r.val) (by omega) t) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, barFace_last_barFront]
  have hs2 :
      (∑ j : Fin (a - r.val + 2), ((-1 : ZMod p) ^ r.val * (-1 : ZMod p) ^ j.val) •
        B r (barFront r.val (by omega) t)
          (barFace j (barBack r.val (a - r.val + 1) (by omega) t))) =
      ((-1 : ZMod p) ^ r.val) •
        B r (barFront r.val (by omega) t) (barBack (r.val + 1) (a - r.val) (by omega) t) +
      (∑ j : Fin (a - r.val + 1), ((-1 : ZMod p) ^ r.val * (-1 : ZMod p) ^ j.succ.val) •
        B r (barFront r.val (by omega) t)
          (barFace j.succ (barBack r.val (a - r.val + 1) (by omega) t))) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, barFace_zero_barBack]
  rw [hs1, hs2]
  have hdiag : ((-1 : ZMod p) ^ (r.val + 1)) •
      B r (barFront r.val (by omega) t) (barBack (r.val + 1) (a - r.val) (by omega) t) +
      ((-1 : ZMod p) ^ r.val) •
      B r (barFront r.val (by omega) t) (barBack (r.val + 1) (a - r.val) (by omega) t) = 0 := by
    rw [← add_smul, pow_succ]
    have h0 : (-1 : ZMod p) ^ r.val * -1 + (-1 : ZMod p) ^ r.val = 0 := by ring
    rw [h0, zero_smul]
  have hlhs :
      (∑ i : Fin (r.val + 1), ((-1 : ZMod p) ^ i.val) •
        B r (barFace i.castSucc (barFront (r.val + 1) (by omega) t))
          (barBack (r.val + 1) (a - r.val) (by omega) t)) +
      ((-1 : ZMod p) ^ (r.val + 1)) •
        B r (barFront r.val (by omega) t) (barBack (r.val + 1) (a - r.val) (by omega) t) +
      (((-1 : ZMod p) ^ r.val) •
        B r (barFront r.val (by omega) t) (barBack (r.val + 1) (a - r.val) (by omega) t) +
      ∑ j : Fin (a - r.val + 1), ((-1 : ZMod p) ^ r.val * (-1 : ZMod p) ^ j.succ.val) •
        B r (barFront r.val (by omega) t)
          (barFace j.succ (barBack r.val (a - r.val + 1) (by omega) t))) =
      (∑ i : Fin (r.val + 1), ((-1 : ZMod p) ^ i.val) •
        B r (barFace i.castSucc (barFront (r.val + 1) (by omega) t))
          (barBack (r.val + 1) (a - r.val) (by omega) t)) +
      (∑ j : Fin (a - r.val + 1), ((-1 : ZMod p) ^ r.val * (-1 : ZMod p) ^ j.succ.val) •
        B r (barFront r.val (by omega) t)
          (barFace j.succ (barBack r.val (a - r.val + 1) (by omega) t))) := by
    rw [add_assoc, ← add_assoc (((-1 : ZMod p) ^ (r.val + 1)) • _), hdiag, zero_add]
  rw [hlhs]
  let A1 : Finset (Fin (a + 2)) := Finset.univ.filter fun i => i.val ≤ r.val
  let A2 : Finset (Fin (a + 2)) := Finset.univ.filter fun i => ¬ (i.val ≤ r.val)
  have hp : (Finset.univ : Finset (Fin (a + 2))) = A1 ∪ A2 := by
    ext x; simp only [Finset.mem_univ, Finset.mem_union, A1, A2, Finset.mem_filter, true_and, true_iff]
    exact Classical.em _
  have hd : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hp, Finset.sum_union hd]
  congr 1
  · symm
    refine Finset.sum_bij (fun i hi => ⟨i.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i1 _ i2 _ h12
      have hv := congrArg (Fin.val (n := r.val + 1)) h12
      exact Fin.ext hv
    · intro i _; refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.le_of_lt_succ i.isLt
    · intro i hi
      have hle : i.val ≤ r.val := (Finset.mem_filter.mp hi).2
      rw [barFace_barFront_le (by omega : r.val + (a - r.val) = a) i hle t,
        barFace_barBack_le (by omega : r.val + (a - r.val) = a) i hle t]; rfl
  · symm
    refine Finset.sum_bij (fun i _ => ⟨i.val - (r.val + 1), by omega⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i1 h1 i2 h2 h12
      have g1 : r.val < i1.val := Nat.lt_of_not_ge (Finset.mem_filter.mp h1).2
      have g2 : r.val < i2.val := Nat.lt_of_not_ge (Finset.mem_filter.mp h2).2
      have hv := congrArg Fin.val h12; dsimp only at hv; exact Fin.ext (by omega)
    · intro j _; refine ⟨⟨r.val + 1 + j.val, by omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i hi
      have hgt : r.val < i.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
      rw [barFace_barFront_gt (by omega : r.val + (a - r.val) = a) i hgt t,
        barFace_barBack_gt (by omega : r.val + (a - r.val) = a) i hgt t]
      have hidx : (⟨i.val - r.val, by omega⟩ : Fin (a - r.val + 2)) =
          (⟨i.val - (r.val + 1), by omega⟩ : Fin (a - r.val + 1)).succ := by ext; simp; omega
      have hpow : (-1 : ZMod p) ^ i.val =
          (-1 : ZMod p) ^ r.val *
            (-1 : ZMod p) ^ ((⟨i.val - (r.val + 1), by omega⟩ : Fin (a - r.val + 1)).succ).val := by
        rw [← pow_add]; congr 1; simp; omega
      rw [hidx, hpow]

/-! ### `liftMap`, `liftHomotopy`, and `tensorHomotopyRight` definitions & basic properties -/

/-- Alexander-Whitney diagonal lift of a graded map `F : TensorChain p G C k → (D k →₀ ZMod p)`. -/
def liftMap (p : ℕ) (G : Type*) {C D : ℕ → Type*}
    (F : ∀ k, TensorChain p G C k →ₗ[ZMod p] (D k →₀ ZMod p)) (n : ℕ) :
    TensorChain p G C n →ₗ[ZMod p] TensorChain p G D n :=
  Finsupp.linearCombination (ZMod p) fun ⟨a, (t, s)⟩ =>
    ∑ r : Fin (a.val + 1),
      tensorProdAt p G (by omega : r.val + (n - r.val) = n)
        (Finsupp.single (barFront r.val (by omega) t) 1)
        (F (n - r.val)
          (tensorSingleAt p G (by omega : (a.val - r.val) + (n - a.val) = n - r.val)
            (barBack r.val (a.val - r.val) (by omega) t) s))

lemma liftMap_tensorSingleAt (p : ℕ) (G : Type*) {C D : ℕ → Type*}
    (F : ∀ k, TensorChain p G C k →ₗ[ZMod p] (D k →₀ ZMod p))
    {a b n : ℕ} (h : a + b = n) (t : BarTuple G a) (s : C b) :
    liftMap p G F n (tensorSingleAt p G h t s) =
      ∑ r : Fin (a + 1),
        tensorProdAt p G (by omega : r.val + (n - r.val) = n)
          (Finsupp.single (barFront r.val (by omega) t) 1)
          (F (n - r.val)
            (tensorSingleAt p G (by omega : (a - r.val) + b = n - r.val)
              (barBack r.val (a - r.val) (by omega) t) s)) := by
  unfold liftMap tensorSingleAt; rw [Finsupp.linearCombination_single, one_smul]
  have hb : n - a = b := by omega
  cases hb; rfl

/-- Koszul-signed Alexander-Whitney diagonal lift of a homotopy `H : TensorChain k → D (k+1)`. -/
def liftHomotopy (p : ℕ) (G : Type*) {C D : ℕ → Type*}
    (H : ∀ k, TensorChain p G C k →ₗ[ZMod p] (D (k + 1) →₀ ZMod p)) (n : ℕ) :
    TensorChain p G C n →ₗ[ZMod p] TensorChain p G D (n + 1) :=
  Finsupp.linearCombination (ZMod p) fun ⟨a, (t, s)⟩ =>
    ∑ r : Fin (a.val + 1),
      ((-1 : ZMod p) ^ r.val) •
        tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
          (Finsupp.single (barFront r.val (by omega) t) 1)
          (H (n - r.val)
            (tensorSingleAt p G (by omega : (a.val - r.val) + (n - a.val) = n - r.val)
              (barBack r.val (a.val - r.val) (by omega) t) s))

lemma liftHomotopy_tensorSingleAt (p : ℕ) (G : Type*) {C D : ℕ → Type*}
    (H : ∀ k, TensorChain p G C k →ₗ[ZMod p] (D (k + 1) →₀ ZMod p))
    {a b n : ℕ} (h : a + b = n) (t : BarTuple G a) (s : C b) :
    liftHomotopy p G H n (tensorSingleAt p G h t s) =
      ∑ r : Fin (a + 1),
        ((-1 : ZMod p) ^ r.val) •
          tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
            (Finsupp.single (barFront r.val (by omega) t) 1)
            (H (n - r.val)
              (tensorSingleAt p G (by omega : (a - r.val) + b = n - r.val)
                (barBack r.val (a - r.val) (by omega) t) s)) := by
  unfold liftHomotopy tensorSingleAt; rw [Finsupp.linearCombination_single, one_smul]
  have hb : n - a = b := by omega
  cases hb; rfl

lemma tensorAction_tensorProdAt (p : ℕ) (G : Type*) [Add G] {D : ℕ → Type*}
    (dAct : ∀ k, G → D k → D k) {a b n : ℕ} (h : a + b = n) (g : G)
    (t : BarTuple G a) (y : D b →₀ ZMod p) :
    tensorAction p G dAct n g (tensorProdAt p G h (Finsupp.single t 1) y) =
      tensorProdAt p G h (Finsupp.single (barTupleShift g t) 1)
        (Finsupp.lmapDomain (ZMod p) (ZMod p) (dAct b g) y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y1 y2 ih1 ih2 => simp [map_add, ih1, ih2]
  | single d c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      tensorProdAt_single, tensorSingleAt, tensorAction]
    have hb : n - a = b := by omega
    cases hb; rfl

lemma tensorOrdIn_tensorSingleAt {p : ℕ} {G V : Type*} {K : SimpComplex V}
    {a b n : ℕ} (h : a + b = n) (t : BarTuple G a) {s : OrdTuple V b} (hs : OrdTupleIn K s) :
    TensorOrdIn K (tensorSingleAt p G h t s) := by
  unfold tensorSingleAt
  have hb : n - a = b := by omega
  cases hb
  exact tensorOrdIn_single hs 1

lemma liftMap_equiv (p : ℕ) (G : Type*) [Add G] {C D : ℕ → Type*}
    (dAct : ∀ k, G → D k → D k)
    (F : ∀ k, TensorChain p G C k →ₗ[ZMod p] (D k →₀ ZMod p))
    (hF : ∀ k g, (F k).comp (tensorActionLeft p G k g) =
      (Finsupp.lmapDomain (ZMod p) (ZMod p) (dAct k g)).comp (F k)) (n : ℕ) (g : G) :
    (liftMap p G F n).comp (tensorActionLeft p G n g) =
      (tensorAction p G dAct n g).comp (liftMap p G F n) := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G C n) =
      tensorSingleAt p G (by omega : a + (n - a) = n) t s := by simp [tensorSingleAt]
  rw [heq]
  have hmain : ∀ (a' b' : ℕ) (hab : a' + b' = n) (t' : BarTuple G a') (s' : C b'),
      liftMap p G F n (tensorActionLeft p G n g (tensorSingleAt p G hab t' s')) =
      tensorAction p G dAct n g (liftMap p G F n (tensorSingleAt p G hab t' s')) := by
    intro a' b' hab t' s'
    rw [tensorActionLeft_tensorSingleAt, liftMap_tensorSingleAt, liftMap_tensorSingleAt, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [tensorAction_tensorProdAt]
    have hFg := congrFun (congrArg DFunLike.coe (hF (n - r.val) g))
      (tensorSingleAt p G (by omega : (a' - r.val) + b' = n - r.val)
        (barBack r.val (a' - r.val) (by omega) t') s')
    simp only [LinearMap.comp_apply, tensorActionLeft_tensorSingleAt] at hFg
    rw [← hFg]; rfl
  exact hmain a (n - a) (by omega) t s

lemma liftHomotopy_equiv (p : ℕ) (G : Type*) [Add G] {C D : ℕ → Type*}
    (dAct : ∀ k, G → D k → D k)
    (H : ∀ k, TensorChain p G C k →ₗ[ZMod p] (D (k + 1) →₀ ZMod p))
    (hH : ∀ k g, (H k).comp (tensorActionLeft p G k g) =
      (Finsupp.lmapDomain (ZMod p) (ZMod p) (dAct (k + 1) g)).comp (H k)) (n : ℕ) (g : G) :
    (liftHomotopy p G H n).comp (tensorActionLeft p G n g) =
      (tensorAction p G dAct (n + 1) g).comp (liftHomotopy p G H n) := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G C n) =
      tensorSingleAt p G (by omega : a + (n - a) = n) t s := by simp [tensorSingleAt]
  rw [heq]
  have hmain : ∀ (a' b' : ℕ) (hab : a' + b' = n) (t' : BarTuple G a') (s' : C b'),
      liftHomotopy p G H n (tensorActionLeft p G n g (tensorSingleAt p G hab t' s')) =
      tensorAction p G dAct (n + 1) g (liftHomotopy p G H n (tensorSingleAt p G hab t' s')) := by
    intro a' b' hab t' s'
    rw [tensorActionLeft_tensorSingleAt, liftHomotopy_tensorSingleAt, liftHomotopy_tensorSingleAt, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, tensorAction_tensorProdAt]; congr 1
    have hHg := congrFun (congrArg DFunLike.coe (hH (n - r.val) g))
      (tensorSingleAt p G (by omega : (a' - r.val) + b' = n - r.val)
        (barBack r.val (a' - r.val) (by omega) t') s')
    simp only [LinearMap.comp_apply, tensorActionLeft_tensorSingleAt] at hHg
    rw [← hHg]; rfl
  exact hmain a (n - a) (by omega) t s

lemma liftMap_comp_right (p : ℕ) (G : Type*) {C D E : ℕ → Type*}
    (F : ∀ k, TensorChain p G C k →ₗ[ZMod p] (D k →₀ ZMod p))
    (f : ∀ k, (D k →₀ ZMod p) →ₗ[ZMod p] (E k →₀ ZMod p)) (n : ℕ) :
    (tensorMapRight p G f n).comp (liftMap p G F n) =
      liftMap p G (fun k => (f k).comp (F k)) n := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G C n) =
      tensorSingleAt p G (by omega : a + (n - a) = n) t s := by simp [tensorSingleAt]
  rw [heq, liftMap_tensorSingleAt, liftMap_tensorSingleAt, map_sum]
  refine Finset.sum_congr rfl fun r _ => by rw [tensorMapRight_tensorProdAt]; rfl

lemma liftHomotopy_comp_right (p : ℕ) (G : Type*) {C D E : ℕ → Type*}
    (H : ∀ k, TensorChain p G C k →ₗ[ZMod p] (D (k + 1) →₀ ZMod p))
    (f : ∀ k, (D k →₀ ZMod p) →ₗ[ZMod p] (E k →₀ ZMod p)) (n : ℕ) :
    (tensorMapRight p G f (n + 1)).comp (liftHomotopy p G H n) =
      liftHomotopy p G (fun k => (f (k + 1)).comp (H k)) n := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G C n) =
      tensorSingleAt p G (by omega : a + (n - a) = n) t s := by simp [tensorSingleAt]
  rw [heq, liftHomotopy_tensorSingleAt, liftHomotopy_tensorSingleAt, map_sum]
  refine Finset.sum_congr rfl fun r _ => by rw [map_smul, tensorMapRight_tensorProdAt]; rfl

lemma liftMap_trivial_right (p : ℕ) (G : Type*) {C D : ℕ → Type*}
    (f : ∀ k, (C k →₀ ZMod p) →ₗ[ZMod p] (D k →₀ ZMod p))
    (F : ∀ k, TensorChain p G C k →ₗ[ZMod p] (D k →₀ ZMod p))
    (hF0 : ∀ k (t : BarTuple G 0) (s : C k),
      F k (tensorSingleAt p G (zero_add k) t s) = f k (Finsupp.single s 1))
    (hFpos : ∀ k a b (h : (a + 1) + b = k) (t : BarTuple G (a + 1)) (s : C b),
      F k (tensorSingleAt p G h t s) = 0) (n : ℕ) :
    liftMap p G F n = tensorMapRight p G f n := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G C n) =
      tensorSingleAt p G (by omega : a + (n - a) = n) t s := by simp [tensorSingleAt]
  rw [heq]
  have hmain : ∀ (a' b' : ℕ) (hab : a' + b' = n) (t' : BarTuple G a') (s' : C b'),
      liftMap p G F n (tensorSingleAt p G hab t' s') =
      tensorMapRight p G f n (tensorSingleAt p G hab t' s') := by
    intro a' b' hab t' s'
    rw [liftMap_tensorSingleAt, ← tensorProdAt_single, tensorMapRight_tensorProdAt]
    rw [Finset.sum_eq_single (Fin.last a')]
    · have hfr : barFront a' (by omega) t' = t' := by funext i; exact congrArg t' (Fin.ext rfl)
      have hb' : n - a' = b' := by omega
      subst b'
      simp only [Fin.val_last, hfr]
      have haux0 : ∀ (q : ℕ) (hq : q = 0) (h1 : q + (n - a') = n - a') (h2 : a' + q = a'),
          F (n - a') (tensorSingleAt p G h1 (barBack a' q h2 t') s') =
            f (n - a') (Finsupp.single s' 1) := by
        rintro _ rfl h1 h2
        exact hF0 (n - a') (barBack a' 0 h2 t') s'
      rw [haux0 (a' - a') (Nat.sub_self a') (by omega) (by omega)]
    · intro r _ hr
      have hlt : r.val < a' := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt) (fun h => hr (Fin.ext h))
      have hauxpos : ∀ (q : ℕ) (hq : q = (a' - r.val - 1) + 1)
          (h1 : q + b' = n - r.val) (h2 : r.val + q = a'),
          F (n - r.val) (tensorSingleAt p G h1 (barBack r.val q h2 t') s') = 0 := by
        rintro _ rfl h1 h2
        exact hFpos (n - r.val) (a' - r.val - 1) b' h1 (barBack r.val _ h2 t') s'
      rw [hauxpos (a' - r.val) (by omega) (by omega) (by omega), map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hmain a (n - a) (by omega) t s

lemma liftMap_factor_aug (p : ℕ) (G V : Type*) {D : ℕ → Type*}
    (c : ∀ k, BarChain p G k →ₗ[ZMod p] (D k →₀ ZMod p))
    {a b n : ℕ} (h : a + (b + 1) = n)
    (x : BarChain p G a) (y : OrdChain p V (b + 1)) :
    liftMap p G (fun k => (c k).comp (tensorRightAug p G V k)) n
      (tensorProdAt p G h x y) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x1 x2 ih1 ih2 => simp [map_add, ih1, ih2]
  | single t c1 =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y1 y2 ih1 ih2 => simp [map_add, ih1, ih2]
    | single s c2 =>
      rw [← mul_one c1, ← smul_eq_mul, ← Finsupp.smul_single,
        ← mul_one c2, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul, LinearMap.smul_apply, tensorProdAt_single, liftMap_tensorSingleAt]
      rw [Finset.sum_eq_zero, smul_zero, smul_zero]
      intro r _; simp only [LinearMap.comp_apply, tensorRightAug_tensorSingleAt_succ, map_zero]

/-! ### Helper for splitting `tensorDiff` on `barBack r t ⊗ s'` -/

private lemma tensorDiff_barBack_zero {p : ℕ} {G V : Type*} {a n : ℕ} (ha : a = n + 1)
    (t : BarTuple G a) (s' : OrdTuple V 0) (r : Fin a) :
    tensorDiff p G (ordDiff p V) (n - r.val)
      (tensorSingleAt p G (by omega : (a - r.val) + 0 = n - r.val + 1)
        (barBack r.val (a - r.val) (by omega) t) s') =
    tensorProdAt p G (by omega : (a - 1 - r.val) + 0 = n - r.val)
      (barDiff p G (a - 1 - r.val)
        (Finsupp.single (barBack r.val (a - 1 - r.val + 1) (by omega) t) 1))
      (Finsupp.single s' 1) := by
  have haux : ∀ (q : ℕ) (hq : a - r.val = q + 1) (h1 : (q + 1) + 0 = n - r.val + 1)
      (h2 : r.val + (q + 1) = a),
      tensorDiff p G (ordDiff p V) (n - r.val)
        (tensorSingleAt p G h1 (barBack r.val (q + 1) h2 t) s') =
      tensorProdAt p G (by omega : q + 0 = n - r.val)
        (barDiff p G q (Finsupp.single (barBack r.val (q + 1) h2 t) 1))
        (Finsupp.single s' 1) := by
    intro q _ h1 h2
    rw [← tensorProdAt_single, tensorDiff_tensorProdAt_succ_zero]
  have hsub : a - r.val = (a - 1 - r.val) + 1 := by omega
  have hstep := haux (a - 1 - r.val) hsub (by omega) (by omega)
  have hcast :
      tensorSingleAt p G (by omega : (a - r.val) + 0 = n - r.val + 1)
        (barBack r.val (a - r.val) (by omega) t) s' =
      tensorSingleAt p G (by omega : ((a - 1 - r.val) + 1) + 0 = n - r.val + 1)
        (barBack r.val ((a - 1 - r.val) + 1) (by omega) t) s' := by
    generalize_proofs p1 p2 p3 p4
    revert p1 p2; rw [hsub]; intro _ _; rfl
  rw [hcast]; exact hstep

private lemma tensorDiff_barBack_succ {p : ℕ} {G V : Type*} {a b1 n : ℕ} (hab : a + (b1 + 1) = n + 1)
    (t : BarTuple G a) (s' : OrdTuple V (b1 + 1)) (r : Fin a) :
    tensorDiff p G (ordDiff p V) (n - r.val)
      (tensorSingleAt p G (by omega : (a - r.val) + (b1 + 1) = n - r.val + 1)
        (barBack r.val (a - r.val) (by omega) t) s') =
    tensorProdAt p G (by omega : (a - 1 - r.val) + (b1 + 1) = n - r.val)
      (barDiff p G (a - 1 - r.val)
        (Finsupp.single (barBack r.val (a - 1 - r.val + 1) (by omega) t) 1))
      (Finsupp.single s' 1) +
    ((-1 : ZMod p) ^ (a - r.val)) •
      tensorProdAt p G (by omega : (a - r.val) + b1 = n - r.val)
        (Finsupp.single (barBack r.val (a - r.val) (by omega) t) 1)
        (ordDiff p V b1 (Finsupp.single s' 1)) := by
  have haux : ∀ (m : ℕ) (hm : m = (a - 1 - r.val) + 1)
      (h1 : m + (b1 + 1) = n - r.val + 1) (h2 : r.val + m = a)
      (h3 : m + b1 = n - r.val),
      tensorDiff p G (ordDiff p V) (n - r.val)
        (tensorSingleAt p G h1 (barBack r.val m h2 t) s') =
      tensorProdAt p G (by omega : (a - 1 - r.val) + (b1 + 1) = n - r.val)
        (barDiff p G (a - 1 - r.val)
          (Finsupp.single (barBack r.val (a - 1 - r.val + 1) (by omega) t) 1))
        (Finsupp.single s' 1) +
      ((-1 : ZMod p) ^ m) •
        tensorProdAt p G h3
          (Finsupp.single (barBack r.val m h2 t) 1)
          (ordDiff p V b1 (Finsupp.single s' 1)) := by
    rintro _ rfl h1 h2 h3
    rw [← tensorProdAt_single, tensorDiff_tensorProdAt_succ_succ]
  exact haux (a - r.val) (by omega) (by omega) (by omega) (by omega)

/-! ### Main theorems: `liftMap_comm_diff`, `liftHomotopy_eq_zero`, `liftHomotopy_eq` -/

/-- Exact chain-map theorem for `liftMap` on `TensorOrdIn K` through degree `M`. -/
theorem liftMap_comm_diff {p : ℕ} {G V : Type*} {D : ℕ → Type*}
    (K : SimpComplex V) (M : ℕ)
    (dDiff' : ∀ k, (D (k + 1) →₀ ZMod p) →ₗ[ZMod p] (D k →₀ ZMod p))
    (F : ∀ k, TensorChain p G (OrdTuple V) k →ₗ[ZMod p] (D k →₀ ZMod p))
    (hF : ∀ k, k + 1 ≤ M → ∀ z : TensorChain p G (OrdTuple V) (k + 1), TensorOrdIn K z →
      dDiff' k (F (k + 1) z) = F k (tensorDiff p G (ordDiff p V) k z))
    (n : ℕ) (hn : n + 1 ≤ M) (z : TensorChain p G (OrdTuple V) (n + 1)) (hz : TensorOrdIn K z) :
    tensorDiff p G dDiff' n (liftMap p G F (n + 1) z) =
      liftMap p G F n (tensorDiff p G (ordDiff p V) n z) := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← mul_one (z b), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul]; congr 1
  rcases b with ⟨⟨a0, ha0⟩, ⟨t0, s0⟩⟩
  have hsK : OrdTupleIn K s0 := hz ⟨⟨a0, ha0⟩, (t0, s0)⟩ hb
  have heq : (Finsupp.single ⟨⟨a0, ha0⟩, (t0, s0)⟩ (1 : ZMod p) : TensorChain p G (OrdTuple V) (n + 1)) =
      tensorSingleAt p G (by omega : a0 + (n + 1 - a0) = n + 1) t0 s0 := by simp [tensorSingleAt]
  rw [heq]
  have hsingle : ∀ (a b' : ℕ) (hab : a + b' = n + 1) (t : BarTuple G a) (s' : OrdTuple V b'),
      OrdTupleIn K s' →
      tensorDiff p G dDiff' n (liftMap p G F (n + 1) (tensorSingleAt p G hab t s')) =
        liftMap p G F n (tensorDiff p G (ordDiff p V) n (tensorSingleAt p G hab t s')) := by
    intro a b' hab t s' hs'
    rw [liftMap_tensorSingleAt, map_sum]
    have hlhs :
        (∑ r : Fin (a + 1), tensorDiff p G dDiff' n
          (tensorProdAt p G (by omega : r.val + (n + 1 - r.val) = n + 1)
            (Finsupp.single (barFront r.val (by omega) t) 1)
            (F (n + 1 - r.val) (tensorSingleAt p G (by omega : (a - r.val) + b' = n + 1 - r.val)
              (barBack r.val (a - r.val) (by omega) t) s')))) =
        (∑ r : Fin a,
          tensorProdAt p G (by omega : r.val + (n - r.val) = n)
            (barDiff p G r.val (Finsupp.single (barFront (r.val + 1) (by omega) t) 1))
            (F (n - r.val) (tensorSingleAt p G (by omega : (a - (r.val + 1)) + b' = n - r.val)
              (barBack (r.val + 1) (a - (r.val + 1)) (by omega) t) s'))) +
        (∑ r : Fin (a + 1),
          if hnr : r.val ≤ n then
            ((-1 : ZMod p) ^ r.val) •
              tensorProdAt p G (by omega : r.val + (n - r.val) = n)
                (Finsupp.single (barFront r.val (by omega) t) 1)
                (F (n - r.val) (tensorDiff p G (ordDiff p V) (n - r.val)
                  (tensorSingleAt p G (by omega : (a - r.val) + b' = n - r.val + 1)
                    (barBack r.val (a - r.val) (by omega) t) s')))
          else 0) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0 : tensorDiff p G dDiff' n
          (tensorProdAt p G (by omega : 0 + (n + 1) = n + 1)
            (Finsupp.single (barFront 0 (by omega) t) 1)
            (F (n + 1) (tensorSingleAt p G (by omega : a + b' = n + 1) (barBack 0 a (by omega) t) s'))) =
          (if hnr : 0 ≤ n then
            ((-1 : ZMod p) ^ 0) •
              tensorProdAt p G (by omega : 0 + n = n)
                (Finsupp.single (barFront 0 (by omega) t) 1)
                (F n (tensorDiff p G (ordDiff p V) n
                  (tensorSingleAt p G (by omega : a + b' = n + 1) (barBack 0 a (by omega) t) s')))
          else 0) := by
        rw [dif_pos (Nat.zero_le n), pow_zero, one_smul, tensorDiff_tensorProdAt_zero_succ]; congr 1
        exact hF n hn _ (tensorOrdIn_tensorSingleAt _ _ hs')
      have hsucc :
          (∑ r : Fin a, tensorDiff p G dDiff' n
            (tensorProdAt p G (by omega : (r.val + 1) + (n + 1 - (r.val + 1)) = n + 1)
              (Finsupp.single (barFront (r.val + 1) (by omega) t) 1)
              (F (n + 1 - (r.val + 1)) (tensorSingleAt p G (by omega : (a - (r.val + 1)) + b' = n + 1 - (r.val + 1))
                (barBack (r.val + 1) (a - (r.val + 1)) (by omega) t) s')))) =
          (∑ r : Fin a,
            tensorProdAt p G (by omega : r.val + (n - r.val) = n)
              (barDiff p G r.val (Finsupp.single (barFront (r.val + 1) (by omega) t) 1))
              (F (n - r.val) (tensorSingleAt p G (by omega : (a - (r.val + 1)) + b' = n - r.val)
                (barBack (r.val + 1) (a - (r.val + 1)) (by omega) t) s'))) +
          (∑ r : Fin a,
            if hnr : r.val + 1 ≤ n then
              ((-1 : ZMod p) ^ (r.val + 1)) •
                tensorProdAt p G (by omega : (r.val + 1) + (n - (r.val + 1)) = n)
                  (Finsupp.single (barFront (r.val + 1) (by omega) t) 1)
                  (F (n - (r.val + 1)) (tensorDiff p G (ordDiff p V) (n - (r.val + 1))
                    (tensorSingleAt p G (by omega : (a - (r.val + 1)) + b' = n - (r.val + 1) + 1)
                      (barBack (r.val + 1) (a - (r.val + 1)) (by omega) t) s')))
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hnr : r.val + 1 ≤ n
        · rw [dif_pos hnr]
          have haux : ∀ (m1 m2 : ℕ) (hm1 : m1 = n - (r.val + 1) + 1) (hm2 : m2 = n - (r.val + 1) + 1)
              (p1 : (r.val + 1) + m1 = n + 1) (p2 : (a - (r.val + 1)) + b' = m1)
              (p3 : r.val + m2 = n) (p4 : (a - (r.val + 1)) + b' = m2),
              tensorDiff p G dDiff' n
                (tensorProdAt p G p1
                  (Finsupp.single (barFront (r.val + 1) (by omega) t) 1)
                  (F m1 (tensorSingleAt p G p2
                    (barBack (r.val + 1) (a - (r.val + 1)) (by omega) t) s'))) =
              tensorProdAt p G p3
                (barDiff p G r.val (Finsupp.single (barFront (r.val + 1) (by omega) t) 1))
                (F m2 (tensorSingleAt p G p4
                  (barBack (r.val + 1) (a - (r.val + 1)) (by omega) t) s')) +
              ((-1 : ZMod p) ^ (r.val + 1)) •
                tensorProdAt p G (by omega : (r.val + 1) + (n - (r.val + 1)) = n)
                  (Finsupp.single (barFront (r.val + 1) (by omega) t) 1)
                  (F (n - (r.val + 1)) (tensorDiff p G (ordDiff p V) (n - (r.val + 1))
                    (tensorSingleAt p G (by omega : (a - (r.val + 1)) + b' = n - (r.val + 1) + 1)
                      (barBack (r.val + 1) (a - (r.val + 1)) (by omega) t) s'))) := by
            rintro _ _ rfl rfl p1 p2 p3 p4
            rw [tensorDiff_tensorProdAt_succ_succ,
              hF (n - (r.val + 1)) (by omega) _ (tensorOrdIn_tensorSingleAt _ _ hs')]
          exact haux (n + 1 - (r.val + 1)) (n - r.val) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
        · rw [dif_neg hnr, add_zero]
          have haux : ∀ (m1 m2 : ℕ) (hm1 : m1 = 0) (hm2 : m2 = 0)
              (p1 : (r.val + 1) + m1 = n + 1) (p2 : (a - (r.val + 1)) + b' = m1)
              (p3 : r.val + m2 = n) (p4 : (a - (r.val + 1)) + b' = m2),
              tensorDiff p G dDiff' n
                (tensorProdAt p G p1
                  (Finsupp.single (barFront (r.val + 1) (by omega) t) 1)
                  (F m1 (tensorSingleAt p G p2
                    (barBack (r.val + 1) (a - (r.val + 1)) (by omega) t) s'))) =
              tensorProdAt p G p3
                (barDiff p G r.val (Finsupp.single (barFront (r.val + 1) (by omega) t) 1))
                (F m2 (tensorSingleAt p G p4
                  (barBack (r.val + 1) (a - (r.val + 1)) (by omega) t) s')) := by
            rintro _ _ rfl rfl p1 p2 p3 p4
            rw [tensorDiff_tensorProdAt_succ_zero]
          exact haux (n + 1 - (r.val + 1)) (n - r.val) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
      exact Eq.trans (congrArg₂ (· + ·) h0 hsucc) (add_left_comm _ _ _)
    rw [hlhs]
    have hterm2 :
        (∑ r : Fin (a + 1),
          if hnr : r.val ≤ n then
            ((-1 : ZMod p) ^ r.val) •
              tensorProdAt p G (by omega : r.val + (n - r.val) = n)
                (Finsupp.single (barFront r.val (by omega) t) 1)
                (F (n - r.val) (tensorDiff p G (ordDiff p V) (n - r.val)
                  (tensorSingleAt p G (by omega : (a - r.val) + b' = n - r.val + 1)
                    (barBack r.val (a - r.val) (by omega) t) s')))
          else 0) =
        (∑ r : Fin a,
          ((-1 : ZMod p) ^ r.val) •
            tensorProdAt p G (by omega : r.val + (n - r.val) = n)
              (Finsupp.single (barFront r.val (by omega) t) 1)
              (F (n - r.val) (tensorProdAt p G (by omega : (a - 1 - r.val) + b' = n - r.val)
                (barDiff p G (a - 1 - r.val)
                  (Finsupp.single (barBack r.val (a - 1 - r.val + 1) (by omega) t) 1))
                (Finsupp.single s' 1)))) +
        (match b', hab, s' with
         | 0, _, _ => 0
         | b1 + 1, _, s1 =>
             ((-1 : ZMod p) ^ a) •
               liftMap p G F n (tensorProdAt p G (by omega : a + b1 = n)
                 (Finsupp.single t 1) (ordDiff p V b1 (Finsupp.single s1 1)))) := by
      cases b' with
      | zero =>
        simp only [add_zero]
        rw [Fin.sum_univ_castSucc, dif_neg (by simp; omega), add_zero]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [dif_pos (by simp; omega)]
        simp only [Fin.val_castSucc]
        rw [tensorDiff_barBack_zero (by omega) t s' r]
      | succ b1 =>
        have hord_lift :
            ((-1 : ZMod p) ^ a) •
              liftMap p G F n (tensorProdAt p G (by omega : a + b1 = n)
                (Finsupp.single t 1) (ordDiff p V b1 (Finsupp.single s' 1))) =
            ∑ r : Fin (a + 1), ((-1 : ZMod p) ^ r.val) •
              tensorProdAt p G (by omega : r.val + (n - r.val) = n)
                (Finsupp.single (barFront r.val (by omega) t) 1)
                (F (n - r.val) (((-1 : ZMod p) ^ (a - r.val)) •
                  tensorProdAt p G (by omega : (a - r.val) + b1 = n - r.val)
                    (Finsupp.single (barBack r.val (a - r.val) (by omega) t) 1)
                    (ordDiff p V b1 (Finsupp.single s' 1)))) := by
          rw [ordDiff, simpDiff_single, map_sum, map_sum, Finset.smul_sum]
          have h1 :
              (∑ i : Fin (b1 + 2), ((-1 : ZMod p) ^ a) •
                liftMap p G F n (tensorProdAt p G (by omega : a + b1 = n) (Finsupp.single t 1)
                  (((-1 : ZMod p) ^ i.val) • Finsupp.single (ordFace i s') 1))) =
              ∑ i : Fin (b1 + 2), ∑ r : Fin (a + 1),
                ((-1 : ZMod p) ^ a * (-1 : ZMod p) ^ i.val) •
                  tensorProdAt p G (by omega : r.val + (n - r.val) = n)
                    (Finsupp.single (barFront r.val (by omega) t) 1)
                    (F (n - r.val) (tensorSingleAt p G (by omega : (a - r.val) + b1 = n - r.val)
                      (barBack r.val (a - r.val) (by omega) t) (ordFace i s'))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, map_smul, smul_smul, tensorProdAt_single, liftMap_tensorSingleAt, Finset.smul_sum]
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_smul, map_smul, smul_smul, map_sum, map_sum, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul, map_smul, smul_smul, tensorProdAt_single]; congr 1
          rw [← pow_add (-1 : ZMod p) r.val (a - r.val), show r.val + (a - r.val) = a by omega]
        dsimp only
        rw [hord_lift, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hlast : (if hnr : (Fin.last a).val ≤ n then
            ((-1 : ZMod p) ^ (Fin.last a).val) •
              tensorProdAt p G (by omega : (Fin.last a).val + (n - (Fin.last a).val) = n)
                (Finsupp.single (barFront (Fin.last a).val (by omega) t) 1)
                (F (n - (Fin.last a).val) (tensorDiff p G (ordDiff p V) (n - (Fin.last a).val)
                  (tensorSingleAt p G (by omega : (a - (Fin.last a).val) + (b1 + 1) = n - (Fin.last a).val + 1)
                    (barBack (Fin.last a).val (a - (Fin.last a).val) (by omega) t) s'))) else 0) =
            ((-1 : ZMod p) ^ (Fin.last a).val) •
              tensorProdAt p G (by omega : (Fin.last a).val + (n - (Fin.last a).val) = n)
                (Finsupp.single (barFront (Fin.last a).val (by omega) t) 1)
                (F (n - (Fin.last a).val) (((-1 : ZMod p) ^ (a - (Fin.last a).val)) •
                  tensorProdAt p G (by omega : (a - (Fin.last a).val) + b1 = n - (Fin.last a).val)
                    (Finsupp.single (barBack (Fin.last a).val (a - (Fin.last a).val) (by omega) t) 1)
                    (ordDiff p V b1 (Finsupp.single s' 1)))) := by
          rw [dif_pos (by simp; omega)]; simp only [Fin.val_last, Nat.sub_self, pow_zero, one_smul]
          congr 3
          have haux : ∀ (m : ℕ) (hm : m = 0) (p1 : m + (b1 + 1) = n - a + 1)
              (p2 : a + m = a) (p3 : m + b1 = n - a),
              tensorDiff p G (ordDiff p V) (n - a)
                (tensorSingleAt p G p1 (barBack a m p2 t) s') =
              tensorProdAt p G p3 (Finsupp.single (barBack a m p2 t) 1)
                (ordDiff p V b1 (Finsupp.single s' 1)) := by
            rintro _ rfl p1 p2 p3
            rw [← tensorProdAt_single, tensorDiff_tensorProdAt_zero_succ]
          exact haux (a - a) (Nat.sub_self a) (by omega) (by omega) (by omega)
        rw [hlast]
        have hcast :
            (∑ r : Fin a, if hnr : r.castSucc.val ≤ n then
              ((-1 : ZMod p) ^ r.castSucc.val) •
                tensorProdAt p G (by omega : r.castSucc.val + (n - r.castSucc.val) = n)
                  (Finsupp.single (barFront r.castSucc.val (by omega) t) 1)
                  (F (n - r.castSucc.val) (tensorDiff p G (ordDiff p V) (n - r.castSucc.val)
                    (tensorSingleAt p G (by omega : (a - r.castSucc.val) + (b1 + 1) = n - r.castSucc.val + 1)
                      (barBack r.castSucc.val (a - r.castSucc.val) (by omega) t) s'))) else 0) =
            (∑ r : Fin a, ((-1 : ZMod p) ^ r.val) •
              tensorProdAt p G (by omega : r.val + (n - r.val) = n)
                (Finsupp.single (barFront r.val (by omega) t) 1)
                (F (n - r.val) (tensorProdAt p G (by omega : (a - 1 - r.val) + (b1 + 1) = n - r.val)
                  (barDiff p G (a - 1 - r.val)
                    (Finsupp.single (barBack r.val (a - 1 - r.val + 1) (by omega) t) 1))
                  (Finsupp.single s' 1)))) +
            (∑ r : Fin a, ((-1 : ZMod p) ^ r.castSucc.val) •
              tensorProdAt p G (by omega : r.castSucc.val + (n - r.castSucc.val) = n)
                (Finsupp.single (barFront r.castSucc.val (by omega) t) 1)
                (F (n - r.castSucc.val) (((-1 : ZMod p) ^ (a - r.castSucc.val)) •
                  tensorProdAt p G (by omega : (a - r.castSucc.val) + b1 = n - r.castSucc.val)
                    (Finsupp.single (barBack r.castSucc.val (a - r.castSucc.val) (by omega) t) 1)
                    (ordDiff p V b1 (Finsupp.single s' 1))))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [dif_pos (by simp; omega)]; simp only [Fin.val_castSucc]
          rw [tensorDiff_barBack_succ hab t s' r, map_add, map_add, smul_add]
        rw [hcast]; abel
    rw [hterm2]
    have hrhs :
        liftMap p G F n (tensorDiff p G (ordDiff p V) n (tensorSingleAt p G hab t s')) =
        (match a, hab, t with
         | 0, _, _ => 0
         | a1 + 1, _, t1 =>
             liftMap p G F n (tensorProdAt p G (by omega : a1 + b' = n)
               (barDiff p G a1 (Finsupp.single t1 1)) (Finsupp.single s' 1))) +
        (match b', hab, s' with
         | 0, _, _ => 0
         | b1 + 1, _, s1 =>
             ((-1 : ZMod p) ^ a) •
               liftMap p G F n (tensorProdAt p G (by omega : a + b1 = n)
                 (Finsupp.single t 1) (ordDiff p V b1 (Finsupp.single s1 1)))) := by
      rw [tensorDiff_tensorSingleAt, tensorDiffBasis.eq_def, map_add]
      congr 1
      · cases a with
        | zero => simp
        | succ a1 => rfl
      · cases b' with
        | zero => simp
        | succ b1 => dsimp only; rw [map_smul]
    rw [hrhs, ← add_assoc]; congr 1
    cases a with
    | zero => simp
    | succ a1 =>
      have haw := aw_bar_sum_identity (p := p) a1 t (fun r x y =>
        tensorProdAt p G (by omega : r.val + (n - r.val) = n) (Finsupp.single x 1)
          (F (n - r.val) (tensorSingleAt p G (by omega : (a1 - r.val) + b' = n - r.val) y s')))
      have h1 :
          (∑ r : Fin (a1 + 1),
            tensorProdAt p G (by omega : r.val + (n - r.val) = n)
              (barDiff p G r.val (Finsupp.single (barFront (r.val + 1) (by omega) t) 1))
              (F (n - r.val) (tensorSingleAt p G (by omega : (a1 + 1 - (r.val + 1)) + b' = n - r.val)
                (barBack (r.val + 1) (a1 + 1 - (r.val + 1)) (by omega) t) s'))) =
          ∑ r : Fin (a1 + 1), ∑ i : Fin (r.val + 2), ((-1 : ZMod p) ^ i.val) •
            tensorProdAt p G (by omega : r.val + (n - r.val) = n)
              (Finsupp.single (barFace i (barFront (r.val + 1) (by omega) t)) 1)
              (F (n - r.val) (tensorSingleAt p G (by omega : (a1 - r.val) + b' = n - r.val)
                (barBack (r.val + 1) (a1 - r.val) (by omega) t) s')) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hsub : tensorSingleAt p G (by omega : (a1 + 1 - (r.val + 1)) + b' = n - r.val)
            (barBack (r.val + 1) (a1 + 1 - (r.val + 1)) (by omega) t) s' =
            tensorSingleAt p G (by omega : (a1 - r.val) + b' = n - r.val)
            (barBack (r.val + 1) (a1 - r.val) (by omega) t) s' := by
          have haux : ∀ (m : ℕ) (hm : m = a1 - r.val) (p1 : m + b' = n - r.val)
              (p2 : (r.val + 1) + m = a1 + 1),
              tensorSingleAt p G p1 (barBack (r.val + 1) m p2 t) s' =
              tensorSingleAt p G (by omega : (a1 - r.val) + b' = n - r.val)
                (barBack (r.val + 1) (a1 - r.val) (by omega) t) s' := by
            rintro _ rfl _ _; rfl
          exact haux (a1 + 1 - (r.val + 1)) (by omega) (by omega) (by omega)
        rw [hsub, barDiff, simpDiff_single, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => by simp only [map_smul, LinearMap.smul_apply]
      have h2 :
          (∑ r : Fin (a1 + 1), ((-1 : ZMod p) ^ r.val) •
            tensorProdAt p G (by omega : r.val + (n - r.val) = n)
              (Finsupp.single (barFront r.val (by omega) t) 1)
              (F (n - r.val) (tensorProdAt p G (by omega : (a1 + 1 - 1 - r.val) + b' = n - r.val)
                (barDiff p G (a1 + 1 - 1 - r.val)
                  (Finsupp.single (barBack r.val (a1 + 1 - 1 - r.val + 1) (by omega) t) 1))
                (Finsupp.single s' 1)))) =
          ∑ r : Fin (a1 + 1), ∑ j : Fin (a1 - r.val + 2),
            ((-1 : ZMod p) ^ r.val * (-1 : ZMod p) ^ j.val) •
              tensorProdAt p G (by omega : r.val + (n - r.val) = n)
                (Finsupp.single (barFront r.val (by omega) t) 1)
                (F (n - r.val) (tensorSingleAt p G (by omega : (a1 - r.val) + b' = n - r.val)
                  (barFace j (barBack r.val (a1 - r.val + 1) (by omega) t)) s')) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [barDiff, simpDiff_single, map_sum, LinearMap.sum_apply, map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          simp only [map_smul, LinearMap.smul_apply, tensorProdAt_single, smul_smul]; rfl
      have h3 :
          liftMap p G F n (tensorProdAt p G (by omega : a1 + b' = n)
            (barDiff p G a1 (Finsupp.single t 1)) (Finsupp.single s' 1)) =
          ∑ i : Fin (a1 + 2), ∑ r : Fin (a1 + 1), ((-1 : ZMod p) ^ i.val) •
            tensorProdAt p G (by omega : r.val + (n - r.val) = n)
              (Finsupp.single (barFront r.val (by omega) (barFace i t)) 1)
              (F (n - r.val) (tensorSingleAt p G (by omega : (a1 - r.val) + b' = n - r.val)
                (barBack r.val (a1 - r.val) (by omega) (barFace i t)) s')) := by
        rw [barDiff, simpDiff_single, map_sum, LinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, LinearMap.smul_apply, map_smul, tensorProdAt_single, liftMap_tensorSingleAt, Finset.smul_sum]
      dsimp only
      rw [h1, h2, h3]; exact haw
  exact hsingle a0 (n + 1 - a0) (by omega) t0 s0 hsK

/-- Exact degree-0 homotopy identity for `liftHomotopy`. -/
theorem liftHomotopy_eq_zero {p : ℕ} {G V : Type*} {D : ℕ → Type*}
    (K : SimpComplex V)
    (dDiff' : ∀ k, (D (k + 1) →₀ ZMod p) →ₗ[ZMod p] (D k →₀ ZMod p))
    (F1 F2 : ∀ k, TensorChain p G (OrdTuple V) k →ₗ[ZMod p] (D k →₀ ZMod p))
    (H : ∀ k, TensorChain p G (OrdTuple V) k →ₗ[ZMod p] (D (k + 1) →₀ ZMod p))
    (hH0 : ∀ z : TensorChain p G (OrdTuple V) 0, TensorOrdIn K z →
      dDiff' 0 (H 0 z) = F1 0 z - F2 0 z)
    (z : TensorChain p G (OrdTuple V) 0) (hz : TensorOrdIn K z) :
    tensorDiff p G dDiff' 0 (liftHomotopy p G H 0 z) =
      liftMap p G F1 0 z - liftMap p G F2 0 z := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← mul_one (z b), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
  congr 1
  rcases b with ⟨⟨a, ha⟩, ⟨t, s⟩⟩
  have hsK : OrdTupleIn K s := hz ⟨⟨a, ha⟩, (t, s)⟩ hb
  have ha0 : a = 0 := by omega
  subst a
  have heq : (Finsupp.single ⟨⟨0, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G (OrdTuple V) 0) =
      tensorSingleAt p G (add_zero 0) t s := by simp [tensorSingleAt]
  rw [heq]
  have hsingle0 : ∀ (t' : BarTuple G 0) (s' : OrdTuple V 0), OrdTupleIn K s' →
      tensorDiff p G dDiff' 0 (liftHomotopy p G H 0 (tensorSingleAt p G (add_zero 0) t' s')) =
      liftMap p G F1 0 (tensorSingleAt p G (add_zero 0) t' s') -
      liftMap p G F2 0 (tensorSingleAt p G (add_zero 0) t' s') := by
    intro t' s' hs'
    rw [liftHomotopy_tensorSingleAt, liftMap_tensorSingleAt, liftMap_tensorSingleAt]
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    change tensorDiff p G dDiff' 0 (((-1 : ZMod p) ^ 0) •
        tensorProdAt p G (by omega : 0 + (0 + 1) = 1) (Finsupp.single (barFront 0 (by omega) t') 1)
          (H 0 (tensorSingleAt p G (by omega : 0 + 0 = 0) (barBack 0 0 (by omega) t') s'))) =
      tensorProdAt p G (by omega : 0 + 0 = 0) (Finsupp.single (barFront 0 (by omega) t') 1)
        (F1 0 (tensorSingleAt p G (by omega : 0 + 0 = 0) (barBack 0 0 (by omega) t') s')) -
      tensorProdAt p G (by omega : 0 + 0 = 0) (Finsupp.single (barFront 0 (by omega) t') 1)
        (F2 0 (tensorSingleAt p G (by omega : 0 + 0 = 0) (barBack 0 0 (by omega) t') s'))
    rw [pow_zero, one_smul, tensorDiff_tensorProdAt_zero_succ, ← map_sub]
    congr 1
    exact hH0 _ (tensorOrdIn_tensorSingleAt _ _ hs')
  exact hsingle0 t s hsK

/-- Exact positive-degree homotopy identity for Koszul-signed `liftHomotopy` on `TensorOrdIn K`
    for ALL `n + 1 <= M` (uses `H` up to degree `M`). -/
theorem liftHomotopy_eq {p : ℕ} {G V : Type*} {D : ℕ → Type*}
    (K : SimpComplex V) (M : ℕ)
    (dDiff' : ∀ k, (D (k + 1) →₀ ZMod p) →ₗ[ZMod p] (D k →₀ ZMod p))
    (F1 F2 : ∀ k, TensorChain p G (OrdTuple V) k →ₗ[ZMod p] (D k →₀ ZMod p))
    (H : ∀ k, TensorChain p G (OrdTuple V) k →ₗ[ZMod p] (D (k + 1) →₀ ZMod p))
    (hH0 : ∀ z : TensorChain p G (OrdTuple V) 0, TensorOrdIn K z →
      dDiff' 0 (H 0 z) = F1 0 z - F2 0 z)
    (hHs : ∀ k, k + 1 ≤ M → ∀ z : TensorChain p G (OrdTuple V) (k + 1), TensorOrdIn K z →
      dDiff' (k + 1) (H (k + 1) z) + H k (tensorDiff p G (ordDiff p V) k z) = F1 (k + 1) z - F2 (k + 1) z)
    (n : ℕ) (hn : n + 1 ≤ M) (z : TensorChain p G (OrdTuple V) (n + 1)) (hz : TensorOrdIn K z) :
    tensorDiff p G dDiff' (n + 1) (liftHomotopy p G H (n + 1) z) +
      liftHomotopy p G H n (tensorDiff p G (ordDiff p V) n z) =
      liftMap p G F1 (n + 1) z - liftMap p G F2 (n + 1) z := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← mul_one (z b), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul,
    map_smul, map_smul, ← smul_add, ← smul_sub]; congr 1
  rcases b with ⟨⟨a0, ha0⟩, ⟨t0, s0⟩⟩
  have hsK : OrdTupleIn K s0 := hz ⟨⟨a0, ha0⟩, (t0, s0)⟩ hb
  have heq : (Finsupp.single ⟨⟨a0, ha0⟩, (t0, s0)⟩ (1 : ZMod p) : TensorChain p G (OrdTuple V) (n + 1)) =
      tensorSingleAt p G (by omega : a0 + (n + 1 - a0) = n + 1) t0 s0 := by simp [tensorSingleAt]
  rw [heq]
  have hsingle : ∀ (a b' : ℕ) (hab : a + b' = n + 1) (t : BarTuple G a) (s' : OrdTuple V b'),
      OrdTupleIn K s' →
      tensorDiff p G dDiff' (n + 1) (liftHomotopy p G H (n + 1) (tensorSingleAt p G hab t s')) +
        liftHomotopy p G H n (tensorDiff p G (ordDiff p V) n (tensorSingleAt p G hab t s')) =
      liftMap p G F1 (n + 1) (tensorSingleAt p G hab t s') -
        liftMap p G F2 (n + 1) (tensorSingleAt p G hab t s') := by
    intro a b' hab t s' hs'
    rw [liftHomotopy_tensorSingleAt, liftMap_tensorSingleAt, liftMap_tensorSingleAt,
      map_sum, ← Finset.sum_sub_distrib]
    have hdiff_H : ∀ (r : Fin (a + 1)),
        dDiff' (n + 1 - r.val)
          (H (n + 1 - r.val) (tensorSingleAt p G (by omega : (a - r.val) + b' = n + 1 - r.val)
            (barBack r.val (a - r.val) (by omega) t) s')) =
        F1 (n + 1 - r.val) (tensorSingleAt p G (by omega : (a - r.val) + b' = n + 1 - r.val)
          (barBack r.val (a - r.val) (by omega) t) s') -
        F2 (n + 1 - r.val) (tensorSingleAt p G (by omega : (a - r.val) + b' = n + 1 - r.val)
          (barBack r.val (a - r.val) (by omega) t) s') -
        (if hnr : r.val ≤ n then
          (show n + 1 - r.val = (n - r.val) + 1 by omega) ▸
            H (n - r.val) (tensorDiff p G (ordDiff p V) (n - r.val)
              (tensorSingleAt p G (by omega : (a - r.val) + b' = n - r.val + 1)
                (barBack r.val (a - r.val) (by omega) t) s')) else 0) := by
      intro r
      by_cases hnr : r.val ≤ n
      · rw [dif_pos hnr]
        have haux : ∀ (m : ℕ) (hm : m = (n - r.val) + 1) (p1 : (a - r.val) + b' = m),
            dDiff' m (H m (tensorSingleAt p G p1 (barBack r.val (a - r.val) (by omega) t) s')) =
            F1 m (tensorSingleAt p G p1 (barBack r.val (a - r.val) (by omega) t) s') -
            F2 m (tensorSingleAt p G p1 (barBack r.val (a - r.val) (by omega) t) s') -
            (hm ▸ H (n - r.val) (tensorDiff p G (ordDiff p V) (n - r.val)
              (tensorSingleAt p G (by omega : (a - r.val) + b' = n - r.val + 1)
                (barBack r.val (a - r.val) (by omega) t) s'))) := by
          rintro _ rfl p1
          exact eq_sub_of_add_eq (hHs (n - r.val) (by omega) _ (tensorOrdIn_tensorSingleAt _ _ hs'))
        exact haux (n + 1 - r.val) (by omega) (by omega)
      · rw [dif_neg hnr, sub_zero]
        have haux : ∀ (m : ℕ) (hm : m = 0) (p1 : (a - r.val) + b' = m),
            dDiff' m (H m (tensorSingleAt p G p1 (barBack r.val (a - r.val) (by omega) t) s')) =
            F1 m (tensorSingleAt p G p1 (barBack r.val (a - r.val) (by omega) t) s') -
            F2 m (tensorSingleAt p G p1 (barBack r.val (a - r.val) (by omega) t) s') := by
          rintro _ rfl p1
          exact hH0 _ (tensorOrdIn_tensorSingleAt _ _ hs')
        exact haux (n + 1 - r.val) (by omega) (by omega)
    have hlhs1 :
        (∑ r : Fin (a + 1), tensorDiff p G dDiff' (n + 1) (((-1 : ZMod p) ^ r.val) •
          tensorProdAt p G (by omega : r.val + ((n + 1 - r.val) + 1) = n + 2)
            (Finsupp.single (barFront r.val (by omega) t) 1)
            (H (n + 1 - r.val) (tensorSingleAt p G (by omega : (a - r.val) + b' = n + 1 - r.val)
              (barBack r.val (a - r.val) (by omega) t) s')))) =
        (∑ r : Fin a, ((-1 : ZMod p) ^ (r.val + 1)) •
          tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
            (barDiff p G r.val (Finsupp.single (barFront (r.val + 1) (by omega) t) 1))
            (H (n - r.val) (tensorSingleAt p G (by omega : (a - (r.val + 1)) + b' = n - r.val)
              (barBack (r.val + 1) (a - (r.val + 1)) (by omega) t) s'))) +
        (∑ r : Fin (a + 1),
          (tensorProdAt p G (by omega : r.val + (n + 1 - r.val) = n + 1)
            (Finsupp.single (barFront r.val (by omega) t) 1)
            (F1 (n + 1 - r.val) (tensorSingleAt p G (by omega : (a - r.val) + b' = n + 1 - r.val)
              (barBack r.val (a - r.val) (by omega) t) s')) -
          tensorProdAt p G (by omega : r.val + (n + 1 - r.val) = n + 1)
            (Finsupp.single (barFront r.val (by omega) t) 1)
            (F2 (n + 1 - r.val) (tensorSingleAt p G (by omega : (a - r.val) + b' = n + 1 - r.val)
              (barBack r.val (a - r.val) (by omega) t) s')))) -
        (∑ r : Fin (a + 1),
          if hnr : r.val ≤ n then
            tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
              (Finsupp.single (barFront r.val (by omega) t) 1)
              (H (n - r.val) (tensorDiff p G (ordDiff p V) (n - r.val)
                (tensorSingleAt p G (by omega : (a - r.val) + b' = n - r.val + 1)
                  (barBack r.val (a - r.val) (by omega) t) s')))
          else 0) := by
      have hterm : ∀ r : Fin (a + 1),
          tensorDiff p G dDiff' (n + 1) (((-1 : ZMod p) ^ r.val) •
            tensorProdAt p G (by omega : r.val + ((n + 1 - r.val) + 1) = n + 2)
              (Finsupp.single (barFront r.val (by omega) t) 1)
              (H (n + 1 - r.val) (tensorSingleAt p G (by omega : (a - r.val) + b' = n + 1 - r.val)
                (barBack r.val (a - r.val) (by omega) t) s'))) =
          (match r.val, r.isLt with
           | 0, _ => 0
           | r1 + 1, _ =>
               ((-1 : ZMod p) ^ (r1 + 1)) •
                 tensorProdAt p G (by omega : r1 + ((n - r1) + 1) = n + 1)
                   (barDiff p G r1 (Finsupp.single (barFront (r1 + 1) (by omega) t) 1))
                   (H (n - r1) (tensorSingleAt p G (by omega : (a - (r1 + 1)) + b' = n - r1)
                     (barBack (r1 + 1) (a - (r1 + 1)) (by omega) t) s'))) +
          (tensorProdAt p G (by omega : r.val + (n + 1 - r.val) = n + 1)
            (Finsupp.single (barFront r.val (by omega) t) 1)
            (F1 (n + 1 - r.val) (tensorSingleAt p G (by omega : (a - r.val) + b' = n + 1 - r.val)
              (barBack r.val (a - r.val) (by omega) t) s')) -
          tensorProdAt p G (by omega : r.val + (n + 1 - r.val) = n + 1)
            (Finsupp.single (barFront r.val (by omega) t) 1)
            (F2 (n + 1 - r.val) (tensorSingleAt p G (by omega : (a - r.val) + b' = n + 1 - r.val)
              (barBack r.val (a - r.val) (by omega) t) s'))) -
          (if hnr : r.val ≤ n then
            tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
              (Finsupp.single (barFront r.val (by omega) t) 1)
              (H (n - r.val) (tensorDiff p G (ordDiff p V) (n - r.val)
                (tensorSingleAt p G (by omega : (a - r.val) + b' = n - r.val + 1)
                  (barBack r.val (a - r.val) (by omega) t) s')))
          else 0) := by
        intro r
        have hsq : (-1 : ZMod p) ^ r.val * (-1 : ZMod p) ^ r.val = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hstep_d : tensorProdAt p G (by omega : r.val + (n + 1 - r.val) = n + 1)
            (Finsupp.single (barFront r.val (by omega) t) 1)
            (dDiff' (n + 1 - r.val) (H (n + 1 - r.val)
              (tensorSingleAt p G (by omega : (a - r.val) + b' = n + 1 - r.val)
                (barBack r.val (a - r.val) (by omega) t) s'))) =
            (tensorProdAt p G (by omega : r.val + (n + 1 - r.val) = n + 1)
              (Finsupp.single (barFront r.val (by omega) t) 1)
              (F1 (n + 1 - r.val) (tensorSingleAt p G (by omega : (a - r.val) + b' = n + 1 - r.val)
                (barBack r.val (a - r.val) (by omega) t) s')) -
            tensorProdAt p G (by omega : r.val + (n + 1 - r.val) = n + 1)
              (Finsupp.single (barFront r.val (by omega) t) 1)
              (F2 (n + 1 - r.val) (tensorSingleAt p G (by omega : (a - r.val) + b' = n + 1 - r.val)
                (barBack r.val (a - r.val) (by omega) t) s'))) -
            (if hnr : r.val ≤ n then
              tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
                (Finsupp.single (barFront r.val (by omega) t) 1)
                (H (n - r.val) (tensorDiff p G (ordDiff p V) (n - r.val)
                  (tensorSingleAt p G (by omega : (a - r.val) + b' = n - r.val + 1)
                    (barBack r.val (a - r.val) (by omega) t) s')))
            else 0) := by
          rw [hdiff_H r, map_sub, map_sub]
          by_cases hnr : r.val ≤ n
          · rw [dif_pos hnr, dif_pos hnr]
            congr 1
            have haux : ∀ (m : ℕ) (hm : m = (n - r.val) + 1) (p1 : r.val + m = n + 1),
                tensorProdAt p G p1 (Finsupp.single (barFront r.val (by omega) t) 1)
                  (hm ▸ H (n - r.val) (tensorDiff p G (ordDiff p V) (n - r.val)
                    (tensorSingleAt p G (by omega : (a - r.val) + b' = n - r.val + 1)
                      (barBack r.val (a - r.val) (by omega) t) s'))) =
                tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
                  (Finsupp.single (barFront r.val (by omega) t) 1)
                  (H (n - r.val) (tensorDiff p G (ordDiff p V) (n - r.val)
                    (tensorSingleAt p G (by omega : (a - r.val) + b' = n - r.val + 1)
                      (barBack r.val (a - r.val) (by omega) t) s'))) := by
              rintro _ rfl _; rfl
            exact haux (n + 1 - r.val) (by omega) (by omega)
          · simp [dif_neg hnr]
        rcases r with ⟨rv, hrv⟩
        cases rv with
        | zero =>
          simp only [Nat.sub_zero, pow_zero, one_smul, zero_add] at hstep_d ⊢
          rw [tensorDiff_tensorProdAt_zero_succ]; exact hstep_d
        | succ r1 =>
          rw [map_smul]
          have htd' : tensorDiff p G dDiff' (n + 1)
              (tensorProdAt p G (by omega : (r1 + 1) + ((n + 1 - (r1 + 1)) + 1) = n + 2)
                (Finsupp.single (barFront (r1 + 1) (by omega) t) 1)
                (H (n + 1 - (r1 + 1)) (tensorSingleAt p G (by omega : (a - (r1 + 1)) + b' = n + 1 - (r1 + 1))
                  (barBack (r1 + 1) (a - (r1 + 1)) (by omega) t) s'))) =
              tensorProdAt p G (by omega : r1 + ((n - r1) + 1) = n + 1)
                (barDiff p G r1 (Finsupp.single (barFront (r1 + 1) (by omega) t) 1))
                (H (n - r1) (tensorSingleAt p G (by omega : (a - (r1 + 1)) + b' = n - r1)
                  (barBack (r1 + 1) (a - (r1 + 1)) (by omega) t) s')) +
              ((-1 : ZMod p) ^ (r1 + 1)) •
                tensorProdAt p G (by omega : (r1 + 1) + (n + 1 - (r1 + 1)) = n + 1)
                  (Finsupp.single (barFront (r1 + 1) (by omega) t) 1)
                  (dDiff' (n + 1 - (r1 + 1)) (H (n + 1 - (r1 + 1))
                    (tensorSingleAt p G (by omega : (a - (r1 + 1)) + b' = n + 1 - (r1 + 1))
                      (barBack (r1 + 1) (a - (r1 + 1)) (by omega) t) s'))) := by
            have haux : ∀ (m : ℕ) (hm : m = n - r1)
                (p1 : (r1 + 1) + (m + 1) = n + 2) (p2 : (a - (r1 + 1)) + b' = m)
                (p3 : (r1 + 1) + m = n + 1),
                tensorDiff p G dDiff' (n + 1)
                  (tensorProdAt p G p1
                    (Finsupp.single (barFront (r1 + 1) (by omega) t) 1)
                    (H m (tensorSingleAt p G p2
                      (barBack (r1 + 1) (a - (r1 + 1)) (by omega) t) s'))) =
                tensorProdAt p G (by omega : r1 + ((n - r1) + 1) = n + 1)
                  (barDiff p G r1 (Finsupp.single (barFront (r1 + 1) (by omega) t) 1))
                  (H (n - r1) (tensorSingleAt p G (by omega : (a - (r1 + 1)) + b' = n - r1)
                    (barBack (r1 + 1) (a - (r1 + 1)) (by omega) t) s')) +
                ((-1 : ZMod p) ^ (r1 + 1)) •
                  tensorProdAt p G p3
                    (Finsupp.single (barFront (r1 + 1) (by omega) t) 1)
                    (dDiff' m (H m (tensorSingleAt p G p2
                      (barBack (r1 + 1) (a - (r1 + 1)) (by omega) t) s'))) := by
              rintro _ rfl p1 p2 p3
              exact tensorDiff_tensorProdAt_succ_succ p G dDiff' p1 _ _
            exact haux (n + 1 - (r1 + 1)) (by omega) (by omega) (by omega) (by omega)
          rw [htd', smul_add, smul_smul, hsq, one_smul, hstep_d, add_sub_assoc]
      rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 2; rw [Fin.sum_univ_succ]; simp
    have hneg_split :
        (∑ r : Fin (a + 1),
          if hnr : r.val ≤ n then
            tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
              (Finsupp.single (barFront r.val (by omega) t) 1)
              (H (n - r.val) (tensorDiff p G (ordDiff p V) (n - r.val)
                (tensorSingleAt p G (by omega : (a - r.val) + b' = n - r.val + 1)
                  (barBack r.val (a - r.val) (by omega) t) s')))
          else 0) =
        (∑ r : Fin a,
          tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
            (Finsupp.single (barFront r.val (by omega) t) 1)
            (H (n - r.val) (tensorProdAt p G (by omega : (a - 1 - r.val) + b' = n - r.val)
              (barDiff p G (a - 1 - r.val)
                (Finsupp.single (barBack r.val (a - 1 - r.val + 1) (by omega) t) 1))
              (Finsupp.single s' 1)))) +
        (match b', hab, s' with
         | 0, _, _ => 0
         | b1 + 1, _, s1 =>
             ((-1 : ZMod p) ^ a) •
               liftHomotopy p G H n (tensorProdAt p G (by omega : a + b1 = n)
                 (Finsupp.single t 1) (ordDiff p V b1 (Finsupp.single s1 1)))) := by
      cases b' with
      | zero =>
        simp only [add_zero]
        rw [Fin.sum_univ_castSucc, dif_neg (by simp; omega), add_zero]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [dif_pos (by simp; omega)]; simp only [Fin.val_castSucc]
        rw [tensorDiff_barBack_zero (by omega) t s' r]
      | succ b1 =>
        have hord_H :
            ((-1 : ZMod p) ^ a) •
              liftHomotopy p G H n (tensorProdAt p G (by omega : a + b1 = n)
                (Finsupp.single t 1) (ordDiff p V b1 (Finsupp.single s' 1))) =
            ∑ r : Fin (a + 1),
              tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
                (Finsupp.single (barFront r.val (by omega) t) 1)
                (H (n - r.val) (((-1 : ZMod p) ^ (a - r.val)) •
                  tensorProdAt p G (by omega : (a - r.val) + b1 = n - r.val)
                    (Finsupp.single (barBack r.val (a - r.val) (by omega) t) 1)
                    (ordDiff p V b1 (Finsupp.single s' 1)))) := by
          rw [ordDiff, simpDiff_single, map_sum, map_sum, Finset.smul_sum]
          have h1 :
              (∑ i : Fin (b1 + 2), ((-1 : ZMod p) ^ a) •
                liftHomotopy p G H n (tensorProdAt p G (by omega : a + b1 = n) (Finsupp.single t 1)
                  (((-1 : ZMod p) ^ i.val) • Finsupp.single (ordFace i s') 1))) =
              ∑ i : Fin (b1 + 2), ∑ r : Fin (a + 1),
                ((-1 : ZMod p) ^ a * (-1 : ZMod p) ^ i.val * (-1 : ZMod p) ^ r.val) •
                  tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
                    (Finsupp.single (barFront r.val (by omega) t) 1)
                    (H (n - r.val) (tensorSingleAt p G (by omega : (a - r.val) + b1 = n - r.val)
                      (barBack r.val (a - r.val) (by omega) t) (ordFace i s'))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, map_smul, smul_smul, tensorProdAt_single, liftHomotopy_tensorSingleAt, Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [smul_smul]
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_smul, map_smul, map_sum, map_sum, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul, map_smul, smul_smul, tensorProdAt_single]; congr 1
          have hsq : (-1 : ZMod p) ^ r.val * (-1 : ZMod p) ^ r.val = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          have har : (-1 : ZMod p) ^ a * (-1 : ZMod p) ^ r.val = (-1 : ZMod p) ^ (a - r.val) := by
            calc (-1 : ZMod p) ^ a * (-1 : ZMod p) ^ r.val
                = (-1 : ZMod p) ^ ((a - r.val) + r.val) * (-1 : ZMod p) ^ r.val := by
                    rw [show a - r.val + r.val = a by omega]
              _ = (-1 : ZMod p) ^ (a - r.val) * ((-1 : ZMod p) ^ r.val * (-1 : ZMod p) ^ r.val) := by
                    rw [pow_add, mul_assoc]
              _ = (-1 : ZMod p) ^ (a - r.val) := by rw [hsq, mul_one]
          calc (-1 : ZMod p) ^ a * (-1 : ZMod p) ^ i.val * (-1 : ZMod p) ^ r.val
              = ((-1 : ZMod p) ^ a * (-1 : ZMod p) ^ r.val) * (-1 : ZMod p) ^ i.val := by ring
            _ = (-1 : ZMod p) ^ (a - r.val) * (-1 : ZMod p) ^ i.val := by rw [har]
        dsimp only
        rw [hord_H, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hlast : (if hnr : (Fin.last a).val ≤ n then
            tensorProdAt p G (by omega : (Fin.last a).val + ((n - (Fin.last a).val) + 1) = n + 1)
              (Finsupp.single (barFront (Fin.last a).val (by omega) t) 1)
              (H (n - (Fin.last a).val) (tensorDiff p G (ordDiff p V) (n - (Fin.last a).val)
                (tensorSingleAt p G (by omega : (a - (Fin.last a).val) + (b1 + 1) = n - (Fin.last a).val + 1)
                  (barBack (Fin.last a).val (a - (Fin.last a).val) (by omega) t) s'))) else 0) =
            tensorProdAt p G (by omega : (Fin.last a).val + ((n - (Fin.last a).val) + 1) = n + 1)
              (Finsupp.single (barFront (Fin.last a).val (by omega) t) 1)
              (H (n - (Fin.last a).val) (((-1 : ZMod p) ^ (a - (Fin.last a).val)) •
                tensorProdAt p G (by omega : (a - (Fin.last a).val) + b1 = n - (Fin.last a).val)
                  (Finsupp.single (barBack (Fin.last a).val (a - (Fin.last a).val) (by omega) t) 1)
                  (ordDiff p V b1 (Finsupp.single s' 1)))) := by
          rw [dif_pos (by simp; omega)]; simp only [Fin.val_last, Nat.sub_self, pow_zero, one_smul]
          congr 2
          have haux : ∀ (m : ℕ) (hm : m = 0) (p1 : m + (b1 + 1) = n - a + 1)
              (p2 : a + m = a) (p3 : m + b1 = n - a),
              tensorDiff p G (ordDiff p V) (n - a)
                (tensorSingleAt p G p1 (barBack a m p2 t) s') =
              tensorProdAt p G p3 (Finsupp.single (barBack a m p2 t) 1)
                (ordDiff p V b1 (Finsupp.single s' 1)) := by
            rintro _ rfl p1 p2 p3
            rw [← tensorProdAt_single, tensorDiff_tensorProdAt_zero_succ]
          exact haux (a - a) (Nat.sub_self a) (by omega) (by omega) (by omega)
        rw [hlast]
        have hcast :
            (∑ r : Fin a, if hnr : r.castSucc.val ≤ n then
              tensorProdAt p G (by omega : r.castSucc.val + ((n - r.castSucc.val) + 1) = n + 1)
                (Finsupp.single (barFront r.castSucc.val (by omega) t) 1)
                (H (n - r.castSucc.val) (tensorDiff p G (ordDiff p V) (n - r.castSucc.val)
                  (tensorSingleAt p G (by omega : (a - r.castSucc.val) + (b1 + 1) = n - r.castSucc.val + 1)
                    (barBack r.castSucc.val (a - r.castSucc.val) (by omega) t) s'))) else 0) =
            (∑ r : Fin a,
              tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
                (Finsupp.single (barFront r.val (by omega) t) 1)
                (H (n - r.val) (tensorProdAt p G (by omega : (a - 1 - r.val) + (b1 + 1) = n - r.val)
                  (barDiff p G (a - 1 - r.val)
                    (Finsupp.single (barBack r.val (a - 1 - r.val + 1) (by omega) t) 1))
                  (Finsupp.single s' 1)))) +
            (∑ r : Fin a,
              tensorProdAt p G (by omega : r.castSucc.val + ((n - r.castSucc.val) + 1) = n + 1)
                (Finsupp.single (barFront r.castSucc.val (by omega) t) 1)
                (H (n - r.castSucc.val) (((-1 : ZMod p) ^ (a - r.castSucc.val)) •
                  tensorProdAt p G (by omega : (a - r.castSucc.val) + b1 = n - r.castSucc.val)
                    (Finsupp.single (barBack r.castSucc.val (a - r.castSucc.val) (by omega) t) 1)
                    (ordDiff p V b1 (Finsupp.single s' 1))))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [dif_pos (by simp; omega)]; simp only [Fin.val_castSucc]
          rw [tensorDiff_barBack_succ hab t s' r, map_add, map_add]
        rw [hcast]; abel
    have hlhs2 :
        liftHomotopy p G H n (tensorDiff p G (ordDiff p V) n (tensorSingleAt p G hab t s')) =
        (match a, hab, t with
         | 0, _, _ => 0
         | a1 + 1, _, t1 =>
             liftHomotopy p G H n (tensorProdAt p G (by omega : a1 + b' = n)
               (barDiff p G a1 (Finsupp.single t1 1)) (Finsupp.single s' 1))) +
        (match b', hab, s' with
         | 0, _, _ => 0
         | b1 + 1, _, s1 =>
             ((-1 : ZMod p) ^ a) •
               liftHomotopy p G H n (tensorProdAt p G (by omega : a + b1 = n)
                 (Finsupp.single t 1) (ordDiff p V b1 (Finsupp.single s1 1)))) := by
      rw [tensorDiff_tensorSingleAt, tensorDiffBasis.eq_def, map_add]
      congr 1
      · cases a with
        | zero => simp
        | succ a1 => rfl
      · cases b' with
        | zero => simp
        | succ b1 => dsimp only; rw [map_smul]
    have hbar_cancel :
        (∑ r : Fin a, ((-1 : ZMod p) ^ (r.val + 1)) •
          tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
            (barDiff p G r.val (Finsupp.single (barFront (r.val + 1) (by omega) t) 1))
            (H (n - r.val) (tensorSingleAt p G (by omega : (a - (r.val + 1)) + b' = n - r.val)
              (barBack (r.val + 1) (a - (r.val + 1)) (by omega) t) s'))) -
        (∑ r : Fin a,
          tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
            (Finsupp.single (barFront r.val (by omega) t) 1)
            (H (n - r.val) (tensorProdAt p G (by omega : (a - 1 - r.val) + b' = n - r.val)
              (barDiff p G (a - 1 - r.val)
                (Finsupp.single (barBack r.val (a - 1 - r.val + 1) (by omega) t) 1))
              (Finsupp.single s' 1)))) +
        (match a, hab, t with
         | 0, _, _ => 0
         | a1 + 1, _, t1 =>
             liftHomotopy p G H n (tensorProdAt p G (by omega : a1 + b' = n)
               (barDiff p G a1 (Finsupp.single t1 1)) (Finsupp.single s' 1))) = 0 := by
      cases a with
      | zero => simp
      | succ a1 =>
        let B : ∀ r : Fin (a1 + 1), BarTuple G r.val → BarTuple G (a1 - r.val) → TensorChain p G D (n + 1) :=
          fun r x y => ((-1 : ZMod p) ^ r.val) •
            tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1) (Finsupp.single x 1)
              (H (n - r.val) (tensorSingleAt p G (by omega : (a1 - r.val) + b' = n - r.val) y s'))
        have haw := aw_bar_sum_identity (p := p) a1 t B
        have h1 :
            (∑ r : Fin (a1 + 1), ((-1 : ZMod p) ^ (r.val + 1)) •
              tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
                (barDiff p G r.val (Finsupp.single (barFront (r.val + 1) (by omega) t) 1))
                (H (n - r.val) (tensorSingleAt p G (by omega : (a1 + 1 - (r.val + 1)) + b' = n - r.val)
                  (barBack (r.val + 1) (a1 + 1 - (r.val + 1)) (by omega) t) s'))) =
            -(∑ r : Fin (a1 + 1), ∑ i : Fin (r.val + 2), ((-1 : ZMod p) ^ i.val) •
              B r (barFace i (barFront (r.val + 1) (by omega) t))
                (barBack (r.val + 1) (a1 - r.val) (by omega) t)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hsub : tensorSingleAt p G (by omega : (a1 + 1 - (r.val + 1)) + b' = n - r.val)
              (barBack (r.val + 1) (a1 + 1 - (r.val + 1)) (by omega) t) s' =
              tensorSingleAt p G (by omega : (a1 - r.val) + b' = n - r.val)
              (barBack (r.val + 1) (a1 - r.val) (by omega) t) s' := by
            have haux : ∀ (m : ℕ) (hm : m = a1 - r.val) (p1 : m + b' = n - r.val)
                (p2 : (r.val + 1) + m = a1 + 1),
                tensorSingleAt p G p1 (barBack (r.val + 1) m p2 t) s' =
                tensorSingleAt p G (by omega : (a1 - r.val) + b' = n - r.val)
                  (barBack (r.val + 1) (a1 - r.val) (by omega) t) s' := by
              rintro _ rfl _ _; rfl
            exact haux (a1 + 1 - (r.val + 1)) (by omega) (by omega) (by omega)
          rw [hsub, barDiff, simpDiff_single, map_sum, LinearMap.sum_apply, Finset.smul_sum,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [B, map_smul, LinearMap.smul_apply, smul_smul, ← neg_smul]
          congr 1; rw [pow_succ]; ring
        have h2 :
            (∑ r : Fin (a1 + 1),
              tensorProdAt p G (by omega : r.val + ((n - r.val) + 1) = n + 1)
                (Finsupp.single (barFront r.val (by omega) t) 1)
                (H (n - r.val) (tensorProdAt p G (by omega : (a1 + 1 - 1 - r.val) + b' = n - r.val)
                  (barDiff p G (a1 + 1 - 1 - r.val)
                    (Finsupp.single (barBack r.val (a1 + 1 - 1 - r.val + 1) (by omega) t) 1))
                  (Finsupp.single s' 1)))) =
            ∑ r : Fin (a1 + 1), ∑ j : Fin (a1 - r.val + 2),
              ((-1 : ZMod p) ^ r.val * (-1 : ZMod p) ^ j.val) •
                B r (barFront r.val (by omega) t)
                  (barFace j (barBack r.val (a1 - r.val + 1) (by omega) t)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [barDiff, simpDiff_single, map_sum, LinearMap.sum_apply, map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [B, map_smul, LinearMap.smul_apply, tensorProdAt_single, smul_smul]
          have hsq : (-1 : ZMod p) ^ r.val * (-1 : ZMod p) ^ r.val = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          have hc : (-1 : ZMod p) ^ r.val * (-1 : ZMod p) ^ j.val * (-1 : ZMod p) ^ r.val =
              (-1 : ZMod p) ^ j.val := by
            calc (-1 : ZMod p) ^ r.val * (-1 : ZMod p) ^ j.val * (-1 : ZMod p) ^ r.val
                = ((-1 : ZMod p) ^ r.val * (-1 : ZMod p) ^ r.val) * (-1 : ZMod p) ^ j.val := by ring
              _ = (-1 : ZMod p) ^ j.val := by rw [hsq, one_mul]
          rw [hc]; rfl
        have h3 :
            liftHomotopy p G H n (tensorProdAt p G (by omega : a1 + b' = n)
              (barDiff p G a1 (Finsupp.single t 1)) (Finsupp.single s' 1)) =
            ∑ i : Fin (a1 + 2), ∑ r : Fin (a1 + 1), ((-1 : ZMod p) ^ i.val) •
              B r (barFront r.val (by omega) (barFace i t))
                (barBack r.val (a1 - r.val) (by omega) (barFace i t)) := by
          rw [barDiff, simpDiff_single, map_sum, LinearMap.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, LinearMap.smul_apply, map_smul, tensorProdAt_single, liftHomotopy_tensorSingleAt,
            Finset.smul_sum]
        dsimp only
        rw [h1, h2, h3, ← haw]; abel
    rw [hlhs1, hneg_split, hlhs2]
    have hdone : ∀ (A M1 B1 C1 D1 : TensorChain p G D (n + 1)),
        A - B1 + D1 = 0 → A + M1 - (B1 + C1) + (D1 + C1) = M1 := by
      intro A M1 B1 C1 D1 h0
      calc A + M1 - (B1 + C1) + (D1 + C1) = (A - B1 + D1) + M1 := by abel
        _ = M1 := by rw [h0, zero_add]
    exact hdone _ _ _ _ _ hbar_cancel
  exact hsingle a0 (n + 1 - a0) (by omega) t0 s0 hsK

/-! ### Koszul-signed right-factor homotopy `tensorHomotopyRight` -/

/-- Koszul-signed right-factor homotopy `(id ⊗ T)` lifting a right-factor chain homotopy `T`. -/
def tensorHomotopyRight (p : ℕ) (G : Type*) {C : ℕ → Type*}
    (T : ∀ k, (C k →₀ ZMod p) →ₗ[ZMod p] (C (k + 1) →₀ ZMod p)) (n : ℕ) :
    TensorChain p G C n →ₗ[ZMod p] TensorChain p G C (n + 1) :=
  Finsupp.linearCombination (ZMod p) fun ⟨a, (t, s)⟩ =>
    ((-1 : ZMod p) ^ a.val) •
      tensorProdAt p G (by omega : a.val + ((n - a.val) + 1) = n + 1)
        (Finsupp.single t 1) (T (n - a.val) (Finsupp.single s 1))

lemma tensorHomotopyRight_tensorProdAt (p : ℕ) (G : Type*) {C : ℕ → Type*}
    (T : ∀ k, (C k →₀ ZMod p) →ₗ[ZMod p] (C (k + 1) →₀ ZMod p))
    {a b n : ℕ} (h : a + b = n) (x : BarChain p G a) (y : C b →₀ ZMod p) :
    tensorHomotopyRight p G T n (tensorProdAt p G h x y) =
      ((-1 : ZMod p) ^ a) • tensorProdAt p G (by omega : a + (b + 1) = n + 1) x (T b y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x1 x2 ih1 ih2 => simp [map_add, ih1, ih2, smul_add]
  | single t c1 =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y1 y2 ih1 ih2 => simp [map_add, ih1, ih2, smul_add]
    | single s c2 =>
      rw [← mul_one c1, ← smul_eq_mul, ← Finsupp.smul_single,
        ← mul_one c2, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul, LinearMap.smul_apply, tensorProdAt_single]
      rw [smul_comm ((-1 : ZMod p) ^ a) c2, smul_comm ((-1 : ZMod p) ^ a) c1]
      congr 2
      unfold tensorSingleAt tensorHomotopyRight
      rw [Finsupp.linearCombination_single, one_smul]
      have hb : n - a = b := by omega
      cases hb; rfl

lemma tensorHomotopyRight_eq (p : ℕ) (G : Type*) {C : ℕ → Type*}
    (cDiff : ∀ k, (C (k + 1) →₀ ZMod p) →ₗ[ZMod p] (C k →₀ ZMod p))
    (f g : ∀ k, (C k →₀ ZMod p) →ₗ[ZMod p] (C k →₀ ZMod p))
    (T : ∀ k, (C k →₀ ZMod p) →ₗ[ZMod p] (C (k + 1) →₀ ZMod p))
    (hT0 : (cDiff 0).comp (T 0) = f 0 - g 0)
    (hTs : ∀ k, (cDiff (k + 1)).comp (T (k + 1)) + (T k).comp (cDiff k) = f (k + 1) - g (k + 1)) :
    ((tensorDiff p G cDiff 0).comp (tensorHomotopyRight p G T 0) =
      tensorMapRight p G f 0 - tensorMapRight p G g 0) ∧
    (∀ n, (tensorDiff p G cDiff (n + 1)).comp (tensorHomotopyRight p G T (n + 1)) +
        (tensorHomotopyRight p G T n).comp (tensorDiff p G cDiff n) =
      tensorMapRight p G f (n + 1) - tensorMapRight p G g (n + 1)) := by
  constructor
  · apply Finsupp.lhom_ext'; rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩; apply LinearMap.ext_ring
    have ha0 : a = 0 := by omega
    subst a
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, Finsupp.lsingle_apply]
    have heq : (Finsupp.single ⟨⟨0, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G C 0) =
        tensorProdAt p G (add_zero 0) (Finsupp.single t 1) (Finsupp.single s 1) := by
      simp [tensorProdAt_single, tensorSingleAt]
    rw [heq, tensorHomotopyRight_tensorProdAt, tensorMapRight_tensorProdAt, tensorMapRight_tensorProdAt,
      pow_zero, one_smul, tensorDiff_tensorProdAt_zero_succ]
    have h0 := congrFun (congrArg DFunLike.coe hT0) (Finsupp.single s 1)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h0
    rw [h0, map_sub]
  · intro n
    apply Finsupp.lhom_ext'; rintro ⟨⟨a0, ha0⟩, ⟨t0, s0⟩⟩; apply LinearMap.ext_ring
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, Finsupp.lsingle_apply]
    have heq : (Finsupp.single ⟨⟨a0, ha0⟩, (t0, s0)⟩ (1 : ZMod p) : TensorChain p G C (n + 1)) =
        tensorProdAt p G (by omega : a0 + (n + 1 - a0) = n + 1) (Finsupp.single t0 1) (Finsupp.single s0 1) := by
      simp [tensorProdAt_single, tensorSingleAt]
    rw [heq]
    have hmain : ∀ (a b : ℕ) (hab : a + b = n + 1) (t : BarTuple G a) (s' : C b),
        tensorDiff p G cDiff (n + 1) (tensorHomotopyRight p G T (n + 1)
          (tensorProdAt p G hab (Finsupp.single t 1) (Finsupp.single s' 1))) +
        tensorHomotopyRight p G T n (tensorDiff p G cDiff n
          (tensorProdAt p G hab (Finsupp.single t 1) (Finsupp.single s' 1))) =
        tensorMapRight p G f (n + 1) (tensorProdAt p G hab (Finsupp.single t 1) (Finsupp.single s' 1)) -
        tensorMapRight p G g (n + 1) (tensorProdAt p G hab (Finsupp.single t 1) (Finsupp.single s' 1)) := by
      intro a b hab t s'
      rw [tensorHomotopyRight_tensorProdAt, tensorMapRight_tensorProdAt, tensorMapRight_tensorProdAt, map_smul]
      have hsq : (-1 : ZMod p) ^ a * (-1 : ZMod p) ^ a = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b1 =>
          simp only [pow_zero, one_smul]
          rw [tensorDiff_tensorProdAt_zero_succ, tensorDiff_tensorProdAt_zero_succ,
            tensorHomotopyRight_tensorProdAt, pow_zero, one_smul, ← map_add]
          have hs := congrFun (congrArg DFunLike.coe (hTs b1)) (Finsupp.single s' 1)
          simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply] at hs
          rw [hs, map_sub]
      | succ a1 =>
        have hneg : (-1 : ZMod p) ^ (a1 + 1) + (-1 : ZMod p) ^ a1 = 0 := by rw [pow_succ]; ring
        cases b with
        | zero =>
          rw [tensorDiff_tensorProdAt_succ_succ, tensorDiff_tensorProdAt_succ_zero,
            tensorHomotopyRight_tensorProdAt, smul_add, smul_smul, hsq, one_smul]
          have h0 := congrFun (congrArg DFunLike.coe hT0) (Finsupp.single s' 1)
          simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h0
          rw [h0, map_sub]
          set X := tensorProdAt p G (by omega : a1 + 1 = n + 1)
            (barDiff p G a1 (Finsupp.single t 1)) (T 0 (Finsupp.single s' 1))
          set Y := tensorProdAt p G hab (Finsupp.single t 1) (f 0 (Finsupp.single s' 1)) -
            tensorProdAt p G hab (Finsupp.single t 1) (g 0 (Finsupp.single s' 1))
          calc ((-1 : ZMod p) ^ (a1 + 1)) • X + Y + ((-1 : ZMod p) ^ a1) • X
              = (((-1 : ZMod p) ^ (a1 + 1)) + ((-1 : ZMod p) ^ a1)) • X + Y := by rw [add_smul]; abel
            _ = Y := by rw [hneg, zero_smul, zero_add]
        | succ b1 =>
          rw [tensorDiff_tensorProdAt_succ_succ, tensorDiff_tensorProdAt_succ_succ,
            map_add, map_smul, tensorHomotopyRight_tensorProdAt, tensorHomotopyRight_tensorProdAt,
            smul_add, smul_smul, smul_smul, hsq, one_smul, one_smul]
          have hs := congrFun (congrArg DFunLike.coe (hTs b1)) (Finsupp.single s' 1)
          simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply] at hs
          set X := tensorProdAt p G (by omega : a1 + (b1 + 2) = n + 1)
            (barDiff p G a1 (Finsupp.single t 1)) (T (b1 + 1) (Finsupp.single s' 1))
          set Y1 := tensorProdAt p G hab (Finsupp.single t 1) (cDiff (b1 + 1) (T (b1 + 1) (Finsupp.single s' 1)))
          set Y2 := tensorProdAt p G hab (Finsupp.single t 1) (T b1 (cDiff b1 (Finsupp.single s' 1)))
          calc ((-1 : ZMod p) ^ (a1 + 1)) • X + Y1 + (((-1 : ZMod p) ^ a1) • X + Y2)
              = (((-1 : ZMod p) ^ (a1 + 1)) + ((-1 : ZMod p) ^ a1)) • X + (Y1 + Y2) := by
                  rw [add_smul]; abel
            _ = Y1 + Y2 := by rw [hneg, zero_smul, zero_add]
            _ = _ := by simp only [Y1, Y2, ← map_add, hs, map_sub]
    exact hmain a0 (n + 1 - a0) (by omega) t0 s0

lemma tensorHomotopyRight_equiv (p : ℕ) (G : Type*) [Add G] {C : ℕ → Type*}
    (cAct : ∀ k, G → C k → C k)
    (T : ∀ k, (C k →₀ ZMod p) →ₗ[ZMod p] (C (k + 1) →₀ ZMod p))
    (hT : ∀ k g, (T k).comp (Finsupp.lmapDomain (ZMod p) (ZMod p) (cAct k g)) =
      (Finsupp.lmapDomain (ZMod p) (ZMod p) (cAct (k + 1) g)).comp (T k)) (n : ℕ) (g : G) :
    (tensorHomotopyRight p G T n).comp (tensorAction p G cAct n g) =
      (tensorAction p G cAct (n + 1) g).comp (tensorHomotopyRight p G T n) := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a0, ha0⟩, ⟨t0, s0⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a0, ha0⟩, (t0, s0)⟩ (1 : ZMod p) : TensorChain p G C n) =
      tensorProdAt p G (by omega : a0 + (n - a0) = n) (Finsupp.single t0 1) (Finsupp.single s0 1) := by
    simp [tensorProdAt_single, tensorSingleAt]
  rw [heq]
  have hmain : ∀ (a b : ℕ) (hab : a + b = n) (t : BarTuple G a) (s : C b),
      tensorHomotopyRight p G T n (tensorAction p G cAct n g (tensorProdAt p G hab (Finsupp.single t 1) (Finsupp.single s 1))) =
      tensorAction p G cAct (n + 1) g (tensorHomotopyRight p G T n (tensorProdAt p G hab (Finsupp.single t 1) (Finsupp.single s 1))) := by
    intro a b hab t s
    rw [tensorAction_tensorProdAt, tensorHomotopyRight_tensorProdAt,
      tensorHomotopyRight_tensorProdAt, map_smul, tensorAction_tensorProdAt]
    congr 2
    exact congrFun (congrArg DFunLike.coe (hT b g)) (Finsupp.single s 1)
  exact hmain a0 (n - a0) (by omega) t0 s0

end BlagojevicTverberg
end
