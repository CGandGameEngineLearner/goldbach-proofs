import Mathlib

namespace DGL
open Polynomial

variable {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    {q : ℕ} {F : V ≃+ V}

private theorem evalPair {P Q : K[X]} (h : Q.natDegree < P.natDegree) :
    ∃ x : K, P.eval x = Q.eval x := by
  have hd : (P - Q).degree ≠ 0 := by
    intro e
    have h0 := natDegree_eq_zero_iff_degree_le_zero.mpr e.le
    rw [natDegree_sub_eq_left_of_natDegree_lt h] at h0
    omega
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (P - Q) hd
  exact ⟨x, by simpa only [Polynomial.IsRoot.def, eval_sub, sub_eq_zero] using hx⟩

private theorem scalarShift (hq : 1 < q) (a b : K) :
    ∃ x : K, x ^ q - b * x = a := by
  have h : (C b * X + C a).natDegree ≤ 1 := by compute_degree!
  obtain ⟨x,hx⟩ := evalPair (P := X ^ q) (Q := C b * X + C a)
    (by rw [natDegree_X_pow]; exact h.trans_lt hq)
  simp only [eval_pow, eval_X, eval_add, eval_mul, eval_C] at hx
  exact ⟨x, by rw [hx]; ring⟩

private theorem nonzeroRoot (hq : 1 < q) (P : K[X]) (hp : P ≠ 0) :
    ∃ x : K, x ≠ 0 ∧ x ^ q * P.eval x = x := by
  obtain ⟨x,hx⟩ := evalPair (P := X ^ (q - 1) * P) (Q := 1)
    (by rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hp, natDegree_X_pow, natDegree_one]; omega)
  simp only [eval_mul, eval_pow, eval_X, eval_one] at hx
  have h0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (show q - 1 ≠ 0 by omega), zero_mul] at hx
    exact zero_ne_one hx
  refine ⟨x,h0,?_⟩
  calc
    _ = x * (x ^ (q-1) * P.eval x) := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hq.le]
    _ = x := by rw [hx,mul_one]

private theorem liftShift (hq : 1 < q)
    (hf : ∀ (a : K) (x : V), F (a • x) = (a ^ q) • F x) (b : K)
    {y : V} (hy : y ∈ Submodule.span K {x : V | F x = x}) :
    ∀ a : K, ∃ v ∈ Submodule.span K {x : V | F x = x}, F v - b • v = a • y := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    intro a
    obtain ⟨c,hc⟩ := scalarShift hq a b
    refine ⟨c • x, Submodule.smul_mem _ c (Submodule.subset_span hx), ?_⟩
    change F x = x at hx
    rw [hf, hx, smul_smul, ← sub_smul, hc]
  | zero => exact fun a => ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ ihx ihy =>
    intro a
    obtain ⟨v,hv,ev⟩ := ihx a
    obtain ⟨w,hw,ew⟩ := ihy a
    refine ⟨v+w, Submodule.add_mem _ hv hw, ?_⟩
    rw [map_add, smul_add, smul_add, ← ev, ← ew]
    abel
  | smul c x _ ih =>
    intro a
    rw [smul_smul]
    exact ih _

private theorem preFixed (hq : 1 < q)
    (hf : ∀ (a : K) (x : V), F (a • x) = (a ^ q) • F x)
    {x : V} (h : F x ∈ Submodule.span K {y : V | F y = y}) :
    x ∈ Submodule.span K {y : V | F y = y} := by
  obtain ⟨v,hv,e⟩ := liftShift hq hf 0 h 1
  rw [zero_smul, sub_zero, one_smul] at e
  exact F.injective e ▸ hv

private theorem diffFixed (hq : 1 < q)
    (hf : ∀ (a : K) (x : V), F (a • x) = (a ^ q) • F x)
    {x : V} (h : F x - x ∈ Submodule.span K {y : V | F y = y}) :
    x ∈ Submodule.span K {y : V | F y = y} := by
  obtain ⟨v,hv,e⟩ := liftShift hq hf 1 h 1
  rw [one_smul, one_smul] at e
  have hx : F (x-v) = x-v := by
    rw [map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mpr e.symm
  simpa only [sub_add_cancel] using Submodule.add_mem _ (Submodule.subset_span
    (show x - v ∈ {y : V | F y = y} from hx)) hv

variable {W S : Submodule K V} {x : V}

private def PolyStep (q : ℕ) (F : V ≃+ V) (W S : Submodule K V) (x : V) : Prop :=
  ∀ y ∈ S, ∃ P : K[X], P.eval 0 = 0 ∧ (P = 0 → y ∈ W) ∧
    ∀ t : K, ∃ v ∈ S, F v + (t ^ q) • y - v - (t ^ q * P.eval t) • x ∈ W

private theorem stepPoly (h : PolyStep q F W S x)
    {y : V} (hy : y ∈ S ⊔ Submodule.span K {x}) :
    ∃ P : K[X], (P = 0 → y ∈ W) ∧
      ∀ t : K, ∃ v ∈ S, F v + (t ^ q) • y - v - (t ^ q * P.eval t) • x ∈ W := by
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨P,hP,h0,hv⟩ := h z hz
  refine ⟨P + C a, ?_, fun t => ?_⟩
  · intro he
    have ha : a = 0 := by
      have hh := congrArg (fun p : K[X] => p.eval 0) he
      simpa [hP] using hh
    rw [ha, zero_smul, add_zero]
    exact h0 (by simpa [ha] using he)
  · obtain ⟨v,hvS,ev⟩ := hv t
    refine ⟨v,hvS,?_⟩
    rw [eval_add, eval_C, mul_add, smul_add, smul_smul, add_smul]
    convert ev using 1
    abel

private theorem stepGrow (hq : 1 < q)
    (hf : ∀ (a : K) (x : V), F (a • x) = (a ^ q) • F x)
    (h : PolyStep q F W S x) : PolyStep q F W (S ⊔ Submodule.span K {x}) (F x) := by
  intro y hy
  obtain ⟨P,hP,hv⟩ := stepPoly h hy
  have hq2 : q < q*q := by nlinarith
  let Q : K[X] := X ^ (q*q-q) * P ^ q
  refine ⟨Q, ?_, ?_, fun t => ?_⟩
  · simp [Q, zero_pow (show q*q-q ≠ 0 by omega)]
  · intro hQ
    apply hP
    by_contra hn
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hn) hQ
  · obtain ⟨v,hvS,ev⟩ := hv t
    refine ⟨v + (t ^ q * P.eval t) • x, Submodule.add_mem _ (Submodule.mem_sup_left hvS)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))), ?_⟩
    have hpow : t ^ q * Q.eval t = (t ^ q * P.eval t) ^ q := by
      dsimp [Q]
      rw [eval_mul, eval_pow, eval_pow, eval_X, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le hq2.le, mul_pow, pow_mul]
    rw [map_add, hf, hpow]
    convert ev using 1
    abel

private theorem nextOutside (hq : 1 < q)
    (hf : ∀ (a : K) (x : V), F (a • x) = (a ^ q) • F x)
    (hle : Submodule.span K {y : V | F y = y} ≤ S) (hne : x ∉ S)
    (h : PolyStep q F (Submodule.span K {y : V | F y = y}) S x) :
    F x ∉ S ⊔ Submodule.span K {x} := by
  intro hy
  obtain ⟨P,hP,hv⟩ := stepPoly h hy
  have hneP : P ≠ 0 := fun he => hne (hle (preFixed hq hf (hP he)))
  obtain ⟨t,ht,et⟩ := nonzeroRoot hq P hneP
  obtain ⟨v,hvS,ev⟩ := hv t
  have hmem : v + t • x ∈ S := by
    apply hle
    apply diffFixed hq hf
    rw [map_add, hf, ← sub_sub]
    rwa [et] at ev
  exact hne ((S.smul_mem_iff ht).mp ((S.add_mem_iff_right hvS).mp hmem))

theorem lang [FiniteDimensional K V] (q : ℕ) (hq : 1 < q) (F : V ≃+ V)
    (hf : ∀ (a : K) (x : V), F (a • x) = (a ^ q) • F x) :
    Submodule.span K {x : V | F x = x} = ⊤ := by
  let W := Submodule.span K {x : V | F x = x}
  apply top_unique
  intro x _
  change x ∈ W
  by_contra hn
  have hg : ∀ n : ℕ, ∃ (S : Submodule K V) (y : V), n ≤ Module.finrank K S ∧
      W ≤ S ∧ y ∉ S ∧ PolyStep q F W S y := by
    intro n
    induction n with
    | zero =>
      refine ⟨W, x, Nat.zero_le _, le_rfl, hn, fun z hz => ?_⟩
      refine ⟨0, eval_zero, fun _ => hz, fun t => ⟨0, W.zero_mem, ?_⟩⟩
      simpa using W.smul_mem (t ^ q) hz
    | succ n ih =>
      obtain ⟨S,y,hS,hle,hy,h⟩ := ih
      have hlt : S < S ⊔ Submodule.span K {y} :=
        lt_of_le_not_ge le_sup_left fun he => hy (he
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
      exact ⟨_, F y, Nat.succ_le_of_lt (hS.trans_lt (Submodule.finrank_lt_finrank_of_lt hlt)),
        hle.trans le_sup_left, nextOutside hq hf hle hy h, stepGrow hq hf h⟩
  obtain ⟨S,y,hS,_⟩ := hg (Module.finrank K V + 1)
  exact Nat.not_succ_le_self _ (hS.trans (Submodule.finrank_le S))

end DGL

