import Mathlib

theorem CompFwd.all : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ H : Subgroup Mˣ,
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    (∀ g : Mˣ, (∀ p, (∀ h : H, val h.val p = 0) → val g p = 0) → g ∈ H) →
    ∀ A : Fin m → H,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * (A i).val.val * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    let cl := fun (K : Subgroup Mˣ) (B : Fin m → M) =>
      ∀ f, (∀ g : K, ev (conj g.val) f = 0) → ev B f = 0
    let closedOrb := fun K : Subgroup Mˣ => ∀ B, cl K B → ∃ g : K, conj g.val = B
    ∀ K : Subgroup Mˣ, K ≤ H → (K.subgroupOf H).Normal →
      (K.subgroupOf H).FiniteIndex →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
      (∀ g : Mˣ, ∀ f, ∃ q, ∀ B : Fin m → M, ev B q = ev (fun i => g.val * B i * (↑(g⁻¹) : M)) f) →
      (closedOrb K → closedOrb H)) := by
  classical
  intro k _ _ _ n m M H val _ A conj ev cl closedOrb K le _ fi _ tr ck B hB
  let T := H ⧸ K.subgroupOf H
  let : Fintype T := Fintype.ofFinite _
  let pull (g : Mˣ) (C : Fin m → M) := fun i => g.val * C i * (↑(g⁻¹) : M)
  have pc (u v : Mˣ) : pull u (conj v) = conj (u * v) := by
    funext i
    simp only [pull,conj,mul_inv_rev,Units.val_mul,mul_assoc]
  have pcan (u : Mˣ) : pull u (pull u⁻¹ B) = B := by
    funext i
    simp [pull,← mul_assoc]
  by_contra hn
  have hh (t : T) : ¬ cl K (pull t.out.val⁻¹ B) := by
    intro h
    obtain ⟨g,hg⟩ := ck _ h
    apply hn
    refine ⟨⟨t.out.val * g.val,H.mul_mem t.out.property (le g.property)⟩,?_⟩
    change conj (t.out.val * g.val) = B
    rw [← pc,hg,pcan]
  have cut (t : T) : ∃ f, (∀ g : K, ev (conj g.val) f = 0) ∧
      ev (pull t.out.val⁻¹ B) f ≠ 0 := by
    have z := hh t
    unfold cl at z
    exact not_forall.mp z |>.imp fun _ a => not_imp.mp a
  choose f hf hnz using cut
  choose q hq using fun t : T => tr t.out.val⁻¹ (f t)
  have eq (t : T) (C : Fin m → M) : ev C (q t) = ev (pull t.out.val⁻¹ C) (f t) := hq t C
  have pe (C : Fin m → M) : ev C (∏ t, q t) = ∏ t, ev C (q t) := by
    unfold ev
    exact map_prod _ _ _
  have hz : ev B (∏ t, q t) = 0 := by
    apply hB
    intro g
    rw [pe]
    let t : T := QuotientGroup.mk g
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    rw [eq,pc]
    have hk : t.out⁻¹ * g ∈ K.subgroupOf H :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' t)
    exact hf t ⟨t.out.val⁻¹ * g.val,hk⟩
  rw [pe] at hz
  exact Finset.prod_ne_zero_iff.mpr (fun t _ => by rw [eq]; exact hnz t) hz

namespace OrbitLift
open MvPolynomial
variable {k : Type} [Field k] {n m : ℕ}
abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev Ind (n m : ℕ) := Fin m × Fin n × Fin n
def co (B : Fin m → Mat k n) : Ind n m → k := fun t => B t.1 t.2.1 t.2.2
def act (g : (Mat k n)ˣ) (B : Fin m → Mat k n) := fun i =>
  g.val * B i * (↑(g⁻¹) : Mat k n)
theorem tr (g : (Mat k n)ˣ) (f : MvPolynomial (Ind n m) k) :
    ∃ q : MvPolynomial (Ind n m) k, ∀ B : Fin m → Mat k n,
      eval (co B) q = eval (co (act g B)) f := by
  let F : Ind n m → MvPolynomial (Ind n m) k := fun t =>
    ∑ z, (∑ u, C (g.val t.2.1 u) * X (t.1,u,z)) * C ((↑(g⁻¹) : Mat k n) z t.2.2)
  refine ⟨aeval F f,fun B => ?_⟩
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | mul_X p i ih => simp only [map_mul,ih,aeval_X]; simp [F,co,act,Matrix.mul_apply]

theorem one (A : Fin m → Mat k n) : act 1 A = A := by funext i; simp [act]
theorem mul (g h : (Mat k n)ˣ) (A : Fin m → Mat k n) : act g (act h A) = act (g*h) A := by
  funext i
  simp [act,mul_inv_rev,mul_assoc]
end OrbitLift



open Polynomial in
theorem BlockEval.line {k ι : Type} [Field k] [Infinite k] (a b : ι → k) (f : MvPolynomial ι k)
    (h : ∀ t : k, t ≠ 0 → MvPolynomial.eval (fun i => a i + t * b i) f = 0) :
    MvPolynomial.eval a f = 0 := by
  have e (g : MvPolynomial ι k) : ∃ p : Polynomial k, ∀ t : k,
      p.eval t = MvPolynomial.eval (fun i => a i + t * b i) g := by
    induction g using MvPolynomial.induction_on with
    | C r => exact ⟨C r,fun _ => by simp⟩
    | add x y hx hy =>
      obtain ⟨p,hp⟩ := hx
      obtain ⟨q,hq⟩ := hy
      exact ⟨p+q,fun t => by simp [hp,hq]⟩
    | mul_X x i hx =>
      obtain ⟨p,hp⟩ := hx
      exact ⟨p*(C (a i)+X*C (b i)),fun t => by simp [hp]; exact Or.inl (mul_comm _ _)⟩
  obtain ⟨p,hp⟩ := e f
  have eq : X * p = 0 := by
    apply Polynomial.funext
    intro t
    by_cases ht : t = 0
    · simp [ht]
    simp [hp,h t ht]
  have ep := (mul_eq_zero.mp eq).resolve_left X_ne_zero
  simpa [ep] using (hp 0).symm


theorem block1165 {k : Type} [Field k] {n m : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) k) (P : Matrix (Fin n) (Fin n) k)
    (hp : P * P = P) (ha : ∀ i, (1-P) * A i * P = 0) (t : k) (ht : t ≠ 0) :
    ∃ g : (Matrix (Fin n) (Fin n) k)ˣ, ∀ i,
      g.val * A i * (↑(g⁻¹) : Matrix (Fin n) (Fin n) k) =
        (P * A i * P + (1-P) * A i * (1-P)) + t • (P * A i * (1-P)) := by
  let Q := 1-P
  have pq : P * Q = 0 := by unfold Q; rw [mul_sub,mul_one,hp,sub_self]
  have qp : Q * P = 0 := by unfold Q; rw [sub_mul,one_mul,hp,sub_self]
  have qq : Q * Q = Q := by
    conv_lhs => lhs; unfold Q
    rw [sub_mul,one_mul,pq,sub_zero]
  have mul (a b : k) (e : a*b=1) : (a • P + Q) * (b • P + Q) = 1 := by
    rw [add_mul,mul_add,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,e,one_smul,hp,
      smul_mul_assoc,pq,smul_zero,mul_smul_comm,qp,smul_zero,qq,add_zero,zero_add]
    exact add_sub_cancel _ _
  refine ⟨⟨t • P + Q,t⁻¹ • P + Q,mul _ _ (mul_inv_cancel₀ ht),mul _ _ (inv_mul_cancel₀ ht)⟩,
    fun i => ?_⟩
  change (t • P + Q) * A i * (t⁻¹ • P + Q) = P * A i * P + Q * A i * Q + t • (P*A i*Q)
  have h : Q * A i * P = 0 := ha i
  rw [add_mul,add_mul,mul_add,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    smul_smul,mul_inv_cancel₀ ht,one_smul,smul_mul_assoc,mul_smul_comm,h,smul_zero,zero_add]
  abel

theorem BL1165.all : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ A : Fin m → M,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * A i * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    ∀ P : M, P * P = P → (∀ i, (1 - P) * A i * P = 0) →
    let D := fun i => P * A i * P + (1 - P) * A i * (1 - P)
    ∀ f, (∀ g : Mˣ, ev (conj g) f = 0) → ev D f = 0) := by
  classical
  intro k _ _ _ n m M A conj ev P hp ha D f h
  refine BlockEval.line (ι:=Fin m × Fin n × Fin n)
    (fun i => D i.1 i.2.1 i.2.2)
    (fun i => (P * A i.1 * (1-P)) i.2.1 i.2.2) f ?_
  intro t ht
  obtain ⟨g,hg⟩ := block1165 A P hp ha t ht
  have eq : (fun i : Fin m × Fin n × Fin n =>
      D i.1 i.2.1 i.2.2 + t * (P * A i.1 * (1-P)) i.2.1 i.2.2) =
      fun i => conj g i.1 i.2.1 i.2.2 := by
    funext i
    unfold conj
    rw [hg]
    rfl
  rw [eq]
  exact h g


theorem SR1163.all : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ A : Fin m → M,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * A i * (↑(g⁻¹) : M)
    ∀ P : M, P * P = P → (∀ i, (1 - P) * A i * P = 0) →
    let D := fun i => P * A i * P + (1 - P) * A i * (1 - P)
    (∃ g : Mˣ, conj g = D) →
    ∃ Q : M, P * Q = Q ∧ Q * P = P ∧ Q * Q = Q ∧ ∀ i, Q * A i = A i * Q) := by
  intro k _ _ _ n m M A conj P pp st D h
  obtain ⟨g,hg⟩ := h
  have ga (i) : g.val * A i = D i * g.val := by
    rw [← congrFun hg i]
    dsimp only [conj]
    rw [mul_assoc, Units.inv_mul, mul_one]
  have pap (i) : P * A i * P = A i * P := by
    have t := st i
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at t
    exact t.symm
  have pd (i) : P * D i = A i * P := by
    dsimp only [D]
    rw [mul_add, ← mul_assoc, ← mul_assoc, pp, pap, ← mul_assoc, ← mul_assoc,
      mul_sub P, mul_one, pp, sub_self, zero_mul, zero_mul, add_zero]
  let W : Submodule k M :=
    ⟨⟨⟨{X | P * X = X ∧ ∀ i, X * A i = A i * X},
       by
        rintro X Y ⟨x,hx⟩ ⟨y,hy⟩
        exact ⟨by rw [mul_add, x, y], fun i => by rw [add_mul, hx, hy, mul_add]⟩⟩,by simp⟩,
       by
        rintro c X ⟨x,hx⟩
        exact ⟨by rw [mul_smul_comm, x], fun i => by rw [smul_mul_assoc, hx, mul_smul_comm]⟩⟩
  let L : W →ₗ[k] M :=
    { toFun := fun x => x.val * P
      map_add' := by intros; exact add_mul _ _ _
      map_smul' := by intros; exact smul_mul_assoc _ _ _ }
  obtain ⟨U,co⟩ := (LinearMap.ker L).exists_isCompl
  let K := (LinearMap.ker L).projection U co
  have kz (x : W) : (K x).val * P = 0 :=
    LinearMap.mem_ker.mp (Submodule.projection_apply_mem co x)
  let T : W →ₗ[k] W :=
    { toFun := fun x => ⟨(x.val * P + (K x).val) * g.val, by
        refine ⟨by rw [← mul_assoc, mul_add, ← mul_assoc, x.property.1, (K x).property.1], ?_⟩
        intro i
        have a : x.val * P * D i = A i * (x.val * P) := by
          rw [mul_assoc, pd, ← mul_assoc, x.property.2, mul_assoc]
        have b : (K x).val * D i = A i * (K x).val := by
          dsimp only [D]
          rw [mul_add, ← mul_assoc, ← mul_assoc, kz, zero_mul, zero_mul, zero_add,
            ← mul_assoc, ← mul_assoc, mul_sub (K x).val, mul_one, kz, sub_zero,
            (K x).property.2, mul_sub, mul_one, mul_assoc, kz, mul_zero, sub_zero]
        rw [mul_assoc, ga, ← mul_assoc, add_mul, a, b, ← mul_add, mul_assoc]⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp only [map_add, Submodule.coe_add, add_mul]
        abel
      map_smul' := by
        intro c x
        apply Subtype.ext
        simp only [map_smul, Submodule.coe_smul_of_tower, RingHom.id_apply, smul_mul_assoc,
          ← smul_add] }
  have inj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun x hx => ?_
    have e : (x.val * P + (K x).val) * g.val = (0 : M) := congrArg Subtype.val hx
    have e' := congrArg (fun t : M => t * (↑g⁻¹ : M)) e
    rw [mul_assoc, Units.mul_inv, mul_one, zero_mul] at e'
    have z := congrArg (fun t : M => t * P) e'
    rw [add_mul, mul_assoc, pp, kz, add_zero, zero_mul] at z
    have t : K x = x := Submodule.projection_apply_of_mem_left co (LinearMap.mem_ker.mpr z)
    rw [z, zero_add, t] at e'
    exact Subtype.ext e'
  have pg : P * g.val ∈ W := by
    exact ⟨by rw [← mul_assoc, pp], fun i => by rw [mul_assoc, ga, ← mul_assoc, pd, mul_assoc]⟩
  obtain ⟨x,hx⟩ := (LinearMap.surjective_of_injective inj) ⟨_, pg⟩
  have e : (x.val * P + (K x).val) * g.val = P * g.val := congrArg Subtype.val hx
  have z := congrArg (fun t : M => t * (↑g⁻¹ : M) * P) e
  rw [mul_assoc _ g.val, Units.mul_inv, mul_one, mul_assoc P g.val, Units.mul_inv,
    mul_one, add_mul, mul_assoc, pp, kz, add_zero] at z
  exact ⟨x.val, x.property.1, z, by
    calc
      _ = x.val * (P * x.val) := by rw [x.property.1]
      _ = _ := by rw [← mul_assoc, z, x.property.1], x.property.2⟩


theorem Closed1164.combine (block : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ A : Fin m → M,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * A i * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    ∀ P : M, P * P = P → (∀ i, (1 - P) * A i * P = 0) →
    let D := fun i => P * A i * P + (1 - P) * A i * (1 - P)
    ∀ f, (∀ g : Mˣ, ev (conj g) f = 0) → ev D f = 0))
    (split : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ A : Fin m → M,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * A i * (↑(g⁻¹) : M)
    ∀ P : M, P * P = P → (∀ i, (1 - P) * A i * P = 0) →
    let D := fun i => P * A i * P + (1 - P) * A i * (1 - P)
    (∃ g : Mˣ, conj g = D) →
    ∃ Q : M, P * Q = Q ∧ Q * P = P ∧ Q * Q = Q ∧ ∀ i, Q * A i = A i * Q)) : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ A : Fin m → M,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * A i * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    (∀ B : Fin m → M, (∀ f, (∀ g : Mˣ, ev (conj g) f = 0) → ev B f = 0) →
      ∃ g : Mˣ, conj g = B) →
    let stable := fun W : Submodule k (Fin n → k) =>
      ∀ i, ∀ x ∈ W, Matrix.mulVec (A i) x ∈ W
    ∀ W, stable W → ∃ U, stable U ∧ IsCompl W U) := by
  classical
  intro k _ _ _ n m M A conj ev closed stable W sw
  obtain ⟨W',hc⟩ := W.exists_isCompl
  let P : M := LinearMap.toMatrix' (W.projection W' hc)
  have pm (x : Fin n → k) : P.mulVec x ∈ W := by
    unfold P
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_mem hc _
  have px (x : Fin n → k) (hx : x ∈ W) : P.mulVec x = x := by
    unfold P
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_left hc ⟨x,hx⟩
  have pp : P * P = P := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,px _ (pm _)]
  have pa (i : Fin m) : (1-P) * A i * P = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
      px _ (sw i _ (pm _)),sub_self,Matrix.zero_mulVec]
  obtain ⟨Q,pq,qp,_,comm⟩ := split k n m A P pp pa (closed _ (block k n m A P pp pa))
  have qm (x : Fin n → k) : Q.mulVec x ∈ W := by
    have h := pm (Q.mulVec x)
    rwa [Matrix.mulVec_mulVec,pq] at h
  let f := (Matrix.toLin' Q).codRestrict W qm
  have hf (x : W) : f x = x := by
    apply Subtype.ext
    change Q.mulVec x.val = x.val
    have h : Q.mulVec (P.mulVec x.val) = P.mulVec x.val := by
      rw [Matrix.mulVec_mulVec,qp]
    rwa [px _ x.property] at h
  refine ⟨LinearMap.ker f,?_,LinearMap.isCompl_of_proj hf⟩
  intro i x hx
  have qx : Q.mulVec x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change Q.mulVec ((A i).mulVec x) = 0
  rw [Matrix.mulVec_mulVec,comm,← Matrix.mulVec_mulVec,qx,Matrix.mulVec_zero]

theorem Assemble1183.closed : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ A : Fin m → M,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * A i * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    (∀ B : Fin m → M, (∀ f, (∀ g : Mˣ, ev (conj g) f = 0) → ev B f = 0) →
      ∃ g : Mˣ, conj g = B) →
    let stable := fun W : Submodule k (Fin n → k) =>
      ∀ i, ∀ x ∈ W, Matrix.mulVec (A i) x ∈ W
    ∀ W, stable W → ∃ U, stable U ∧ IsCompl W U) := by
  exact Closed1164.combine BL1165.all SR1163.all

-- Reuses trace_radical_nilpotent from Conjectures.LanglandsBridges.TraceRadicalColumnProducts
-- Goldbach-Proofs, Apache-2.0. Public source SHA256 08e357422b00c4eca0df4c054fcca798d54111f5d60735a8915e07f08ea98fa2.

namespace TraceRadicalColumnProductsProof

open Polynomial in
theorem trace_radical_nilpotent {K : Type} [Field K] [CharZero K] {n : ℕ}
    (R : Subalgebra K (Matrix (Fin n) (Fin n) K)) (A : Matrix (Fin n) (Fin n) K)
    (hA : A ∈ R) (hI : ∀ B ∈ R, Matrix.trace (B * A) = 0) : IsNilpotent A := by
  have hχ0 : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  obtain ⟨g, hg, hndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.charpoly hχ0 0
  obtain ⟨m, hm⟩ : ∃ m, m = A.charpoly.rootMultiplicity 0 := ⟨_, rfl⟩
  rw [← hm] at hg
  simp only [map_zero, sub_zero] at hg hndvd
  have hcop : IsCoprime ((X : K[X]) ^ (m + 1)) g :=
    ((Polynomial.irreducible_X).coprime_iff_not_dvd.mpr hndvd).pow_left
  obtain ⟨u, v, huv⟩ := hcop
  have hpoly : (u * X ^ (m + 1)) * (u * X ^ (m + 1)) =
      u * X ^ (m + 1) - (u * v * X) * (X ^ m * g) := by
    linear_combination (u * X ^ (m + 1)) * huv
  have hE2 : aeval A (u * X ^ (m + 1)) * aeval A (u * X ^ (m + 1)) =
      aeval A (u * X ^ (m + 1)) := by
    rw [← map_mul (aeval A), hpoly, map_sub, map_mul (aeval A) (u * v * X) (X ^ m * g), ← hg,
      Matrix.aeval_self_charpoly, mul_zero, sub_zero]
  have hEBA : aeval A (u * X ^ (m + 1)) = aeval A (u * X ^ m) * A := by
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
  have hBR : aeval A (u * X ^ m) ∈ R := by
    have h := (aeval (⟨A, hA⟩ : R) (u * X ^ m)).2
    rwa [Polynomial.aeval_subalgebra_coe] at h
  have htr : Matrix.trace (aeval A (u * X ^ (m + 1))) = 0 := by
    rw [hEBA]
    exact hI _ hBR
  have hE0 : aeval A (u * X ^ (m + 1)) = 0 := by
    have hid : IsIdempotentElem (Matrix.toLin' (aeval A (u * X ^ (m + 1)))) := by
      show Matrix.toLin' (aeval A (u * X ^ (m + 1))) * Matrix.toLin' (aeval A (u * X ^ (m + 1)))
        = Matrix.toLin' (aeval A (u * X ^ (m + 1)))
      rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hE2]
    have htr' : LinearMap.trace K (Fin n → K) (Matrix.toLin' (aeval A (u * X ^ (m + 1)))) = 0 := by
      rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)),
        LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
      exact htr
    have h0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hid).mp htr'
    exact (LinearEquiv.map_eq_zero_iff Matrix.toLin').mp h0
  refine ⟨m + 1, ?_⟩
  have hpoly2 : (X : K[X]) ^ (m + 1) =
      X ^ (m + 1) * (u * X ^ (m + 1)) + (v * X) * (X ^ m * g) := by
    linear_combination (-(X ^ (m + 1) : K[X])) * huv
  have h3 : aeval A ((X : K[X]) ^ (m + 1)) =
      aeval A (X ^ (m + 1) * (u * X ^ (m + 1)) + (v * X) * (X ^ m * g)) := by
    rw [← hpoly2]
  rw [map_add, map_mul (aeval A) (X ^ (m + 1)) (u * X ^ (m + 1)),
    map_mul (aeval A) (v * X) (X ^ m * g), ← hg, Matrix.aeval_self_charpoly,
    mul_zero, add_zero, hE0, mul_zero, map_pow, aeval_X] at h3
  exact h3

end TraceRadicalColumnProductsProof


theorem Assemble1183.word : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (n : ℕ)
      (R : Subalgebra k (Matrix (Fin n) (Fin n) k)),
      let stable := fun W : Submodule k (Fin n → k) =>
        ∀ A ∈ R, ∀ x ∈ W, Matrix.mulVec A x ∈ W
      (∀ W, stable W → ∃ U, stable U ∧ IsCompl W U) →
      ∀ A ∈ R, (∀ B ∈ R, Matrix.trace (A * B) = 0) → A = 0) := by
  intro k _ _ n R stable semis A ha tr
  apply Matrix.mulVec_injective
  funext x
  rw [Matrix.zero_mulVec]
  let y := A.mulVec x
  let L : R →ₗ[k] (Fin n → k) :=
    { toFun := fun B => B.val.mulVec y
      map_add' := fun B C => Matrix.add_mulVec B.val C.val y
      map_smul' := fun c B => Matrix.smul_mulVec c B.val y }
  let W := LinearMap.range L
  have sw : stable W := by
    rintro B hb _ ⟨C,rfl⟩
    exact ⟨⟨B*C.val,R.mul_mem hb C.property⟩,(Matrix.mulVec_mulVec y B C.val).symm⟩
  have hy : y ∈ W := ⟨1, Matrix.one_mulVec y⟩
  obtain ⟨U, su, compl⟩ := semis W sw
  have hx : x ∈ W ⊔ U := by rw [compl.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨w, hw, u, hu, e⟩ := Submodule.mem_sup.mp hx
  have he : A.mulVec w + A.mulVec u = y := by
    rw [← Matrix.mulVec_add, e]
  have h0 : A.mulVec u = 0 := by
    apply Submodule.disjoint_def.mp compl.disjoint _ _ (su A ha u hu)
    rw [← he] at hy
    exact (W.add_mem_iff_right (sw A ha w hw)).mp hy
  rw [h0, add_zero] at he
  obtain ⟨⟨B,hb⟩, rfl⟩ := hw
  change A.mulVec (B.mulVec y) = y at he
  rw [Matrix.mulVec_mulVec] at he
  have nil := TraceRadicalColumnProductsProof.trace_radical_nilpotent R (A * B)
    (R.mul_mem ha hb) (by
      intro C hc
      rw [Matrix.trace_mul_comm, mul_assoc]
      exact tr _ (R.mul_mem hb hc))
  obtain ⟨m, hm⟩ := nil
  have fix (i : ℕ) : ((A * B)^i).mulVec y = y := by
    induction i with
    | zero => rw [pow_zero, Matrix.one_mulVec]
    | succ i ih => rw [pow_succ, ← Matrix.mulVec_mulVec, he, ih]
  have hz := fix m
  rw [hm, Matrix.zero_mulVec] at hz
  exact hz.symm

theorem Assemble1183.all (asc : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ H : Subgroup Mˣ,
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    (∀ g : Mˣ, (∀ p, (∀ h : H, val h.val p = 0) → val g p = 0) → g ∈ H) →
    (∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥) →
    ∀ A : Fin m → H,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * (A i).val.val * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    let cl := fun (K : Subgroup Mˣ) (B : Fin m → M) =>
      ∀ f, (∀ g : K, ev (conj g.val) f = 0) → ev B f = 0
    let closedOrb := fun K : Subgroup Mˣ => ∀ B, cl K B → ∃ g : K, conj g.val = B
    closedOrb H → closedOrb ⊤)) : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ H : Subgroup Mˣ,
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    (∀ g : Mˣ, (∀ p, (∀ h : H, val h.val p = 0) → val g p = 0) → g ∈ H) →
    (∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥) →
    ∀ A : Fin m → H,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * (A i).val.val * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    let cl := fun (K : Subgroup Mˣ) (B : Fin m → M) =>
      ∀ f, (∀ g : K, ev (conj g.val) f = 0) → ev B f = 0
    let closedOrb := fun K : Subgroup Mˣ => ∀ B, cl K B → ∃ g : K, conj g.val = B
    ∀ K : Subgroup Mˣ, K ≤ H → (K.subgroupOf H).Normal →
      (K.subgroupOf H).FiniteIndex →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
    closedOrb K →
    let R := Algebra.adjoin k (Set.range (fun i => (A i).val.val))
    ∀ x ∈ R, (∀ y ∈ R, Matrix.trace (x * y) = 0) → x = 0) := by

  intro k _ _ _ n m M H val hc red A conj ev cl closedOrb K le norm fi kc ck R
  have ch : closedOrb H := CompFwd.all k n m H hc A K le norm fi kc
    (fun g f => OrbitLift.tr g f) ck
  have ct : closedOrb ⊤ := asc k n m H hc red A ch
  have cg (B : Fin m → M) (hb : ∀ f, (∀ g : Mˣ, ev (conj g) f = 0) → ev B f = 0) :
      ∃ g : Mˣ, conj g = B := by
    obtain ⟨g,hg⟩ := ct B (fun f hf => hb f (fun u => hf ⟨u,Subgroup.mem_top _⟩))
    exact ⟨g.val,hg⟩
  apply Assemble1183.word k n R
  intro W hw
  obtain ⟨U,hu,co⟩ := Assemble1183.closed k n m (fun i => (A i).val.val) cg W
    (fun i => hw _ (Algebra.subset_adjoin (Set.mem_range_self i)))
  refine ⟨U,?_,co⟩
  intro B hb
  refine Algebra.adjoin_induction (p := fun b _ => ∀ x ∈ U, Matrix.mulVec b x ∈ U)
    ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨i,rfl⟩
    exact hu i
  · intro c x hx
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact U.smul_mem c hx
  · intro a b _ _ ha hb' x hx
    rw [Matrix.add_mulVec]
    exact U.add_mem (ha x hx) (hb' x hx)
  · intro a b _ _ ha hb' x hx
    rw [← Matrix.mulVec_mulVec]
    exact ha _ (hb' x hx)
