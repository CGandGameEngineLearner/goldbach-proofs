import Mathlib
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Semisimple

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


namespace OrbitLift
open MvPolynomial
variable {k : Type} [Field k] {n m : ℕ}
abbrev Pair (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)
def pair (g : (Mat k n)ˣ) : Pair n → k :=
  Sum.elim (fun t => g.val t.1 t.2) (fun t => (↑(g⁻¹) : Mat k n) t.1 t.2)
theorem graph (K : Subgroup (Mat k n)ˣ)
    (hk : ∀ g : (Mat k n)ˣ, (∀ p : MvPolynomial (Fin n × Fin n) k, (∀ u : K,
      eval (fun t => u.val.val t.1 t.2) p = 0) → eval (fun t => g.val t.1 t.2) p = 0) → g ∈ K)
    (x : Pair n → k) (cl : ∀ p, (∀ y ∈ Set.range (fun u : K => pair u.val), eval y p = 0) →
         eval x p = 0) : x ∈ Set.range (fun u : K => pair u.val) := by
  let L : Mat k n := Matrix.of fun i j => x (.inl (i,j))
  let R : Mat k n := Matrix.of fun i j => x (.inr (i,j))
  have a : L * R = 1 := by
    ext i j
    let p : MvPolynomial (Pair n) k := (∑ u : Fin n, X (.inl (i,u)) * X (.inr (u,j))) -
      C ((1 : Mat k n) i j)
    have h : eval x p = 0 := by
      apply cl
      rintro _ ⟨u,rfl⟩
      have e := congrArg (fun w : Mat k n => w i j) (Units.mul_inv u.val)
      simpa [p,pair,sub_eq_zero,Matrix.mul_apply] using e
    simpa [p,sub_eq_zero,L,R,Matrix.mul_apply] using h
  let g : (Mat k n)ˣ := ⟨L,R,a,mul_eq_one_comm.mp a⟩
  have hg : g ∈ K := by
    apply hk
    intro p hp
    have h := cl (rename Sum.inl p) (by
      rintro _ ⟨u,rfl⟩
      rw [eval_rename]
      exact hp u)
    rw [eval_rename] at h
    exact h
  refine ⟨⟨g,hg⟩,?_⟩
  funext t
  rcases t with ⟨i,j⟩|⟨i,j⟩ <;> rfl

noncomputable def coord (A : Fin m → Mat k n) (t : Ind n m) : MvPolynomial (Pair n) k :=
  ∑ i, (∑ z, X (.inl (t.2.1,z)) * C (A t.1 z i)) * X (.inr (i,t.2.2))
theorem coord_act (A : Fin m → Mat k n) (g : (Mat k n)ˣ) :
    (fun t => eval (pair g) (coord A t)) = co (act g A) := by
  funext t
  simp [pair,coord,co,act,Matrix.mul_apply]
end OrbitLift


open OrbitLift MvPolynomial in
theorem OCB.main (chev : ∀ (k I J : Type) [Field k] [IsAlgClosed k] [Fintype I] [Fintype J]
    (S : Set (I → k)) (F : J → MvPolynomial I k),
    (∀ x : I → k, (∀ p, (∀ y ∈ S, eval y p = 0) → eval x p = 0) → x ∈ S) → S.Nonempty →
    let T := (fun x => fun j => eval x (F j)) '' S
    ∃ f, (∃ y ∈ T, eval y f ≠ 0) ∧ ∀ z,
      (∀ p, (∀ y ∈ T, eval y p = 0) → eval z p = 0) → eval z f ≠ 0 → z ∈ T) :
(by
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
    ∀ K : Subgroup Mˣ, K ≤ H →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
      ∃ f, ev (conj 1) f ≠ 0 ∧ ∀ B, cl K B → ev B f ≠ 0 → ∃ g : K, conj g.val = B) := by
  intro k _ _ _ n m M H val hc A conj ev cl K le hk
  let a := fun i => (A i).val.val
  let S := Set.range fun g : K => pair g.val
  let F := coord a
  let T := (fun x => fun j => eval x (F j)) '' S
  have aux (x) (hx : x ∈ T) : ∃ g : K, co (conj g.val) = x := by
    obtain ⟨_,⟨g,rfl⟩,rfl⟩ := hx
    exact ⟨g,(coord_act a g.val).symm⟩
  have sub (g : K) : co (conj g.val) ∈ T := by
    exact ⟨pair g.val,⟨g,rfl⟩,coord_act a g.val⟩
  obtain ⟨f,⟨y,hy,ny⟩,pr⟩ := chev k _ _ S F (graph K hk) (Set.range_nonempty _)
  obtain ⟨g,rfl⟩ := aux y hy
  obtain ⟨q,lq⟩ := OrbitLift.tr g.val f
  have rot (u : K) : act g.val (conj u.val) = conj (g*u).val := OrbitLift.mul g.val u.val a
  refine ⟨q,?_,?_⟩
  · change eval (co (conj (1 : K).val)) q ≠ 0
    rw [lq,rot,mul_one]
    exact ny
  intro B hb hq
  have mem : co (act g.val B) ∈ T := by
    apply pr
    · intro p hp
      obtain ⟨r,hr⟩ := OrbitLift.tr g.val p
      rw [← hr]
      apply hb
      intro u
      change eval (co (conj u.val)) r = 0
      rw [hr,rot]
      exact hp _ (sub _)
    rw [← lq]
    exact hq
  obtain ⟨u,hu⟩ := aux _ mem
  have eq : act g.val B = conj u.val := by
    funext i
    ext r s
    exact (congrFun hu (i,r,s)).symm
  refine ⟨g⁻¹ * u,?_⟩
  change act (g.val⁻¹ * u.val) a = B
  rw [← OrbitLift.mul]
  change act g.val⁻¹ (conj u.val) = B
  rw [← eq,OrbitLift.mul,inv_mul_cancel,OrbitLift.one]


namespace OrbitChev

open Topology MvPolynomial

theorem uniform {k J : Type} [Field k] (C : (J → k) → Prop)
    (U : Set (PrimeSpectrum (MvPolynomial J k))) (hu : IsConstructible U) :
    ∀ r : MvPolynomial J k, (∃ z, C z ∧ eval z r ≠ 0) →
      ∃ f : MvPolynomial J k, (∃ z, C z ∧ eval z f ≠ 0) ∧
        (∀ z, C z → eval z f ≠ 0 → eval z r ≠ 0) ∧
        ∀ x y, C x → C y → eval x f ≠ 0 → eval y f ≠ 0 →
          (pointToPoint x ∈ U ↔ pointToPoint y ∈ U) := by
  classical
  induction hu using IsConstructible.empty_union_induction with
  | open_retrocompact U ho _ =>
    intro r hr
    by_cases h : ∃ z, C z ∧ eval z r ≠ 0 ∧ pointToPoint z ∈ U
    · obtain ⟨z,hz,rz,zu⟩ := h
      obtain ⟨s,hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp ho.isClosed_compl
      have bad : pointToPoint z ∉ PrimeSpectrum.zeroLocus s := by
        rw [← hs]
        exact not_not.mpr zu
      rw [PrimeSpectrum.mem_zeroLocus] at bad
      obtain ⟨p,hp,pz⟩ := Set.not_subset.mp bad
      have aux (x : J → k) : p ∈ (pointToPoint (k:=k) x).asIdeal ↔ eval x p = 0 := by
        rw [← aeval_eq_eval]
        exact mem_vanishingIdeal_singleton_iff x p
      have good (x : J → k) (hx : eval x (r*p) ≠ 0) : pointToPoint x ∈ U := by
        by_contra hx'
        have h0 : pointToPoint x ∈ PrimeSpectrum.zeroLocus s :=
          hs ▸ (show pointToPoint (k:=k) x ∈ Uᶜ from hx')
        have h1 := (aux x).mp ((PrimeSpectrum.mem_zeroLocus _ _).mp h0 hp)
        exact hx (by rw [map_mul,h1,mul_zero])
      refine ⟨r*p,⟨z,hz,?_⟩,?_,fun x y _ _ hx hy => iff_of_true (good x hx) (good y hy)⟩
      · rw [map_mul]
        exact mul_ne_zero rz (mt (aux z).mpr pz)
      · intro x _ hx h0
        exact hx (by rw [map_mul,h0,zero_mul])
    · refine ⟨r,hr,fun _ _ hx => hx,?_⟩
      exact fun x y cx cy hx hy => iff_of_false (fun j => h ⟨x,cx,hx,j⟩) (fun j => h ⟨y,cy,hy,j⟩)
  | union s _ t _ ih jh =>
    intro r hr
    obtain ⟨p,hp,pr,hps⟩ := ih r hr
    obtain ⟨q,hq,qp,hqt⟩ := jh p hp
    exact ⟨q,hq,fun x hx rx => pr x hx (qp x hx rx),fun x y cx cy hx hy =>
      or_congr (hps x y cx cy (qp x cx hx) (qp y cy hy)) (hqt x y cx cy hx hy)⟩
  | compl s _ ih =>
    intro r hr
    obtain ⟨p,hp,pr,hps⟩ := ih r hr
    exact ⟨p,hp,pr,fun x y cx cy hx hy => not_congr (hps x y cx cy hx hy)⟩

theorem prin (k I J : Type) [Field k] [IsAlgClosed k] [Fintype I] [Fintype J]
    (S : Set (I → k)) (F : J → MvPolynomial I k)
    (closed : ∀ x : I → k, (∀ p, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
      MvPolynomial.eval x p = 0) → x ∈ S) (ne : S.Nonempty) :
    let T := (fun x => fun j => MvPolynomial.eval x (F j)) '' S
    ∃ f, (∃ y ∈ T, MvPolynomial.eval y f ≠ 0) ∧
      ∀ z, (∀ p, (∀ y ∈ T, MvPolynomial.eval y p = 0) → MvPolynomial.eval z p = 0) →
      MvPolynomial.eval z f ≠ 0 → z ∈ T := by
  classical
  intro T
  let R := MvPolynomial.vanishingIdeal k S
  let φ : MvPolynomial J k →+* MvPolynomial I k := (aeval F).toRingHom
  let U := PrimeSpectrum.comap φ '' PrimeSpectrum.zeroLocus (R : Set (MvPolynomial I k))
  have hφ : φ.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k (MvPolynomial J k))
    have eq : φ.comp (algebraMap k (MvPolynomial J k)) = algebraMap k (MvPolynomial I k) :=
      RingHom.ext (fun a => (aeval F).commutes a)
    rw [eq,RingHom.finiteType_algebraMap]
    infer_instance
  have cu : IsConstructible U := by
    apply PrimeSpectrum.isConstructible_comap_image hφ
    have fg : R.FG := IsNoetherian.noetherian R
    exact ((PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg fg).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl).of_compl
  have ev (x : I → k) (p : MvPolynomial J k) :
      eval x (φ p) = eval (fun j => eval x (F j)) p := by
    have eq : (aeval x).comp (aeval F) = (aeval (fun j => eval x (F j)) :
        MvPolynomial J k →ₐ[k] k) := by
      ext j
      rw [AlgHom.comp_apply,aeval_X,aeval_X,aeval_eq_eval]
    have hx := DFunLike.congr_fun eq p
    rw [AlgHom.comp_apply,aeval_eq_eval,aeval_eq_eval] at hx
    exact hx
  have mem {L : Type} (y : L → k) (p : MvPolynomial L k) :
      p ∈ (pointToPoint (k:=k) y).asIdeal ↔ eval y p = 0 := by
    rw [← aeval_eq_eval]
    exact mem_vanishingIdeal_singleton_iff y p
  have eq (z : J → k) : pointToPoint z ∈ U ↔ z ∈ T := by
    constructor
    · rintro ⟨P,hp,he⟩
      obtain ⟨M,hm,le⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
      obtain ⟨x,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal k hm
      have xs : x ∈ S := by
        apply closed
        intro p hz
        apply (mem x p).mp
        apply le
        apply (PrimeSpectrum.mem_zeroLocus _ _).mp hp
        exact (MvPolynomial.mem_vanishingIdeal_iff.mpr fun y hy =>
          by rw [aeval_eq_eval]; exact hz y hy)
      refine ⟨x,xs,?_⟩
      funext j
      let p := (X j : MvPolynomial J k) - C (z j)
      have pm : p ∈ (pointToPoint (k:=k) z).asIdeal := (mem z p).mpr (by simp [p])
      rw [← he] at pm
      have hz := (mem x (φ p)).mp (le pm)
      rw [ev] at hz
      simpa [p,sub_eq_zero] using hz
    · rintro ⟨x,hx,rfl⟩
      refine ⟨pointToPoint x,?_,?_⟩
      · rw [PrimeSpectrum.mem_zeroLocus]
        intro p hp
        exact (mem x p).mpr (by simpa only [aeval_eq_eval] using
          (MvPolynomial.mem_vanishingIdeal_iff.mp hp x hx))
      apply PrimeSpectrum.ext
      apply Ideal.ext
      intro p
      change φ p ∈ (pointToPoint (k:=k) x).asIdeal ↔ _
      rw [mem,mem,ev]
  let D := fun z : J → k => ∀ p : MvPolynomial J k, (∀ y ∈ T, eval y p = 0) → eval z p = 0
  have td : ∀ y ∈ T, D y := fun y hy _ h => h y hy
  obtain ⟨u,hu⟩ := ne
  have t0 : (fun j => eval u (F j)) ∈ T := ⟨u,hu,rfl⟩
  obtain ⟨f,⟨w,hw,nw⟩,_,same⟩ := uniform D U cu 1 ⟨_,td _ t0,by simp⟩
  have ex : ∃ y ∈ T, eval y f ≠ 0 := by
    by_contra! hh
    exact nw (hw f hh)
  obtain ⟨y,hy,ny⟩ := ex
  exact ⟨f,⟨y,hy,ny⟩,fun z hz nz => (eq z).mp
    ((same y z (td y hy) hz ny nz).mp ((eq y).mpr hy))⟩

end OrbitChev


theorem CompTake.coset : (by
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
    ∀ K : Subgroup Mˣ, K ≤ H → (K.subgroupOf H).Normal →
      (K.subgroupOf H).FiniteIndex →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
    ∀ B, cl K B → ∃ C : Fin m → H, (fun i => (C i).val.val) = B ∧
      ∀ i, (C i).val * (A i).val⁻¹ ∈ K) := by
  classical
  intro k _ _ _ n m M H val _ _ A conj ev cl K le norm _ closed B hb
  let D := fun (Y : Fin m → M) (i : Fin m) => Y i * (↑((A i).val⁻¹) : M)
  have dk (g : K) (i : Fin m) : ∃ u : K, u.val.val = D (conj g.val) i := by
    let t := g.val * ((A i).val * g.val⁻¹ * (A i).val⁻¹)
    have tk : t ∈ K := K.mul_mem g.property
      (norm.conj_mem (⟨g.val⁻¹,le (K.inv_mem g.property)⟩ : H) (K.inv_mem g.property) (A i))
    refine ⟨⟨t,tk⟩,?_⟩
    simp only [t, D, conj, Units.val_mul, mul_assoc]
  let p (i : Fin m) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m × Fin n × Fin n) k) :=
    Matrix.of (fun r s => ∑ t, MvPolynomial.X (i,r,t) *
      MvPolynomial.C ((↑((A i).val⁻¹) : M) t s))
  have pe (Y : Fin m → M) (i : Fin m) :
      (p i).map (MvPolynomial.eval (fun t : Fin m × Fin n × Fin n => Y t.1 t.2.1 t.2.2)) =
      D Y i := by
    ext r s
    simp [p,D]
    exact Matrix.mul_apply.symm
  have det (Y : Fin m → M) (i : Fin m) :
      ev Y ((p i).det - 1) = (D Y i).det - 1 := by
    unfold ev
    rw [map_sub,map_one,RingHom.map_det]
    exact congrArg (fun a : M => a.det - 1) (pe Y i)
  have unit (i : Fin m) : IsUnit (D B i) := by
    have h : ev B ((p i).det - 1) = 0 := by
      apply hb
      intro g
      rw [det]
      unfold D conj
      rw [Matrix.det_mul, Matrix.det_mul_comm _ (↑(g.val⁻¹) : M),← mul_assoc,Units.inv_mul,
        one_mul,← Matrix.det_mul,Units.mul_inv,Matrix.det_one,sub_self]
    rw [det,sub_eq_zero] at h
    rw [Matrix.isUnit_iff_isUnit_det,h]
    exact isUnit_one
  have low (i : Fin m) : (unit i).unit ∈ K := by
    apply closed
    intro f hf
    let q := MvPolynomial.aeval (fun t : Fin n × Fin n => p i t.1 t.2) f
    have qe (Y : Fin m → M) : ev Y q =
        MvPolynomial.eval (fun t : Fin n × Fin n => D Y i t.1 t.2) f := by
      unfold q ev
      clear hf q
      induction f using MvPolynomial.induction_on with
      | C r => simp
      | add x y hx hy => simp only [map_add,hx,hy]
      | mul_X x t hx =>
        rw [map_mul,MvPolynomial.aeval_X,map_mul,hx,map_mul,MvPolynomial.eval_X]
        congr 1
        exact congrArg (fun a : M => a t.1 t.2) (pe Y i)
    unfold val
    rw [IsUnit.unit_spec,← qe]
    apply hb
    intro g
    obtain ⟨u,hu⟩ := dk g i
    rw [qe,← hu]
    exact hf u
  refine ⟨fun i => ⟨(unit i).unit * (A i).val,H.mul_mem (le (low i)) (A i).property⟩,?_,?_⟩
  · funext i
    simp only [Units.val_mul,IsUnit.unit_spec,D,mul_assoc,Units.inv_mul,mul_one]
  · intro i
    change (unit i).unit * (A i).val * (A i).val⁻¹ ∈ K
    rw [mul_inv_cancel_right]
    exact low i


theorem Wit1184.ex : (by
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
    ∀ K : Subgroup Mˣ, K ≤ H → (K.subgroupOf H).Normal →
      (K.subgroupOf H).FiniteIndex →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
    (∀ X, cl K X → ∃ C : Fin m → H, (fun i => (C i).val.val) = X ∧
      ∀ i, (C i).val * (A i).val⁻¹ ∈ K) →
    (∀ g : Mˣ, ∀ f, ∃ q, ∀ B : Fin m → M,
        ev B q = ev (fun i => g.val * B i * (↑(g⁻¹) : M)) f) →
    (∀ B : Fin m → H,
      let move := fun (g : K) (i : Fin m) => g.val.val * (B i).val.val * (↑(g.val⁻¹) : M)
      ∃ f, ev (fun i => (B i).val.val) f ≠ 0 ∧ ∀ C,
        (∀ p, (∀ g : K, ev (move g) p = 0) → ev C p = 0) → ev C f ≠ 0 → ∃ g : K, move g = C) →
    (∀ B : Fin m → H,
      let move := fun (g : K) (i : Fin m) => g.val.val * (B i).val.val * (↑(g.val⁻¹) : M)
      (∀ C, (∀ f, (∀ g : K, ev (move g) f = 0) → ev C f = 0) → ∃ g : K, move g = C) →
      let R := Algebra.adjoin k (Set.range (fun i => (B i).val.val))
      ∀ x ∈ R, (∀ y ∈ R, Matrix.trace (x * y) = 0) → x = 0) →
    ∃ B : Fin m → H, cl K (fun i => (B i).val.val) ∧
      (∀ i, (B i).val * (A i).val⁻¹ ∈ K) ∧
      (∀ f, (∀ g : K, ev (conj g.val) f = ev (conj 1) f) →
        ev (fun i => (B i).val.val) f = ev (conj 1) f) ∧
      let move := fun (g : K) (i : Fin m) => g.val.val * (B i).val.val * (↑(g.val⁻¹) : M)
      (∀ C, (∀ f, (∀ g : K, ev (move g) f = 0) → ev C f = 0) → ∃ g : K, move g = C) ∧
    let R := Algebra.adjoin k (Set.range (fun i => (B i).val.val))
    ∀ x ∈ R, (∀ y ∈ R, Matrix.trace (x * y) = 0) → x = 0) := by
  classical
  intro k _ _ _ n m M H val _ _ A conj ev cl K _ _ _ _ co tr pr ass
  let X := Fin m → M
  let P := MvPolynomial (Fin m × Fin n × Fin n) k
  let act := fun (g : K) (x : X) (i : Fin m) => g.val.val * x i * (↑(g.val⁻¹) : M)
  let a : X := fun i => (A i).val.val
  have one (x : X) : act 1 x = x := by funext; simp [act]
  have mul (g h : K) (x : X) : act g (act h x) = act (g*h) x := by
    funext
    simp [act,mul_assoc]
  let J : X → Ideal P := fun x => ⨅ g : K,
    RingHom.ker (MvPolynomial.eval (fun t : Fin m × Fin n × Fin n => act g x t.1 t.2.1 t.2.2))
  have mem (x : X) (f : P) : f ∈ J x ↔ ∀ g : K, ev (act g x) f = 0 := by
    simp only [J,Ideal.mem_iInf,RingHom.mem_ker]
    rfl
  have le (x y : X) (hy : ∀ f : P, f ∈ J x → ev y f = 0) : J x ≤ J y := by
    intro f hf
    apply (mem _ _).mpr
    intro g
    obtain ⟨q,hq⟩ := tr g.val f
    have he (z : X) : ev z q = ev (act g z) f := hq z
    rw [← he]
    apply hy
    apply (mem _ _).mpr
    intro h
    rw [he,mul]
    exact (mem _ _).mp hf (g*h)
  let S : Set X := {x | J a ≤ J x}
  have ne : S.Nonempty := ⟨a,show J a ≤ J a from le_rfl⟩
  let x := Function.argmaxOn J S ne
  have hx : J a ≤ J x := Function.argmaxOn_mem J S ne
  have hcl : cl K x := by
    intro f hf
    have e := (mem _ _).mp (hx ((mem _ f).mpr hf)) 1
    rwa [one] at e
  obtain ⟨B,hB,hc⟩ := co x hcl
  let b : X := fun i => (B i).val.val
  change b = x at hB
  have hb : cl K b := hB.symm ▸ hcl
  have hclosed : ∀ C : X, (∀ f, (∀ g : K, ev (act g b) f = 0) → ev C f = 0) →
      ∃ g : K, act g b = C := by
    intro C hC
    have bc := le b C (fun f hf => hC f ((mem _ _).mp hf))
    have xc : J x ≤ J C := hB ▸ bc
    have cm : C ∈ S := hx.trans xc
    have cb : J C ≤ J b := by
      rw [hB]
      exact le_of_eq (eq_of_le_of_not_lt xc (Function.not_argmaxOn_lt J S cm)).symm
    obtain ⟨f,hf,hpr⟩ := pr B
    have hit : ∃ g : K, ev (act g C) f ≠ 0 := by
      by_contra! he
      have e := (mem _ _).mp (cb ((mem _ f).mpr he)) 1
      rw [one] at e
      exact hf e
    obtain ⟨g,hg⟩ := hit
    have up (p : P) (hp : ∀ u : K, ev (act u b) p = 0) : ev (act g C) p = 0 :=
      (mem _ _).mp (bc ((mem _ _).mpr hp)) g
    obtain ⟨u,hu⟩ := hpr _ up hg
    change act u b = act g C at hu
    exact ⟨g⁻¹*u,by rw [← mul,hu,mul,inv_mul_cancel,one]⟩
  refine ⟨B,hb,hc,?_,hclosed,ass B hclosed⟩
  intro f hf
  have he := hb (f - MvPolynomial.C (ev (conj 1) f)) (by
    intro g
    simp only [ev,map_sub,MvPolynomial.eval_C,sub_eq_zero]
    exact hf g)
  simp only [ev,map_sub,MvPolynomial.eval_C,sub_eq_zero] at he
  exact he

theorem WitnessConditional.final (asc : (by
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
    ∀ K : Subgroup Mˣ, K ≤ H → (K.subgroupOf H).Normal →
      (K.subgroupOf H).FiniteIndex →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
    ∃ B : Fin m → H, cl K (fun i => (B i).val.val) ∧
      (∀ i, (B i).val * (A i).val⁻¹ ∈ K) ∧
      (∀ f, (∀ g : K, ev (conj g.val) f = ev (conj 1) f) →
        ev (fun i => (B i).val.val) f = ev (conj 1) f) ∧
      let move := fun (g : K) (i : Fin m) => g.val.val * (B i).val.val * (↑(g.val⁻¹) : M)
      (∀ C, (∀ f, (∀ g : K, ev (move g) f = 0) → ev C f = 0) → ∃ g : K, move g = C) ∧
    let R := Algebra.adjoin k (Set.range (fun i => (B i).val.val))
    ∀ x ∈ R, (∀ y ∈ R, Matrix.trace (x * y) = 0) → x = 0) := by
  intro k _ _ _ n m M H val hc red A conj ev cl K le norm fi kc
  exact Wit1184.ex k n m H hc red A K le norm fi kc
    (CompTake.coset k n m H hc red A K le norm fi kc) (fun g f => OrbitLift.tr g f)
    (fun B => by
      simpa [Units.val_one, one_mul, mul_one] using
        OCB.main OrbitChev.prin k n m H hc B K le kc)
    (fun B => Assemble1183.all asc k n m H hc red B K le norm fi kc)
theorem CompRev.all : (by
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
      (∀ g : Mˣ, ∀ f, ∃ q, ∀ B : Fin m → M,
        ev B q = ev (fun i => g.val * B i * (↑(g⁻¹) : M)) f) →
      (∃ f, ev (conj 1) f ≠ 0 ∧ ∀ B, cl K B → ev B f ≠ 0 → ∃ g : K, conj g.val = B) →
      (closedOrb H → closedOrb K)) := by
  intro k _ _ _ n m M H val _ A conj ev cl closedOrb K le norm fi _ tr pr ch B hb
  have pull (u : Mˣ) (f) : ∃ q, ∀ v : Mˣ, ev (conj v) q = ev (conj (u*v)) f := by
    obtain ⟨q,hq⟩ := tr u f
    refine ⟨q,fun v => ?_⟩
    rw [hq]
    simp only [conj, mul_inv_rev, Units.val_mul, mul_assoc]
  have bh : cl H B := fun p hp => hb p (fun z => hp ⟨z.val, le z.property⟩)
  obtain ⟨g,rfl⟩ := ch B bh
  have left (u v : Mˣ) (hu : u ∈ K) (hv : cl K (conj v)) :
      cl K (conj (u*v)) := by
    intro p hp
    obtain ⟨q,hq⟩ := pull u p
    rw [← hq]
    apply hv
    intro z
    rw [hq]
    exact hp ⟨u*z.val,K.mul_mem hu z.property⟩
  have way (u : Mˣ) (hu : u ∈ K) :
      ∃ t : Mˣ, t ∈ K ∧ g.val * u = t * g.val := by
    refine ⟨g.val * u * g.val⁻¹,?_,by simp [mul_assoc]⟩
    exact norm.conj_mem ⟨u,le hu⟩ hu g
  have powers (j : ℕ) : cl K (conj (g.val ^ j)) := by
    induction j with
    | zero =>
      rw [pow_zero]
      exact fun p hp => hp 1
    | succ j ih =>
      rw [pow_succ']
      intro p hp
      obtain ⟨q,hq⟩ := pull g.val p
      rw [← hq]
      apply ih
      intro u
      obtain ⟨t,ht,e⟩ := way u.val u.property
      rw [hq,e]
      exact left t _ ht hb p hp
  obtain ⟨j,hj,_,hjK⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fi.index_ne_zero g
  have ip : cl K (conj g.val⁻¹) := by
    have mem : g.val ^ j ∈ K := hjK
    have e : (g.val ^ j)⁻¹ * g.val ^ (j-1) = g.val⁻¹ := by
      cases j with
      | zero => omega
      | succ j => rw [pow_succ, mul_inv_rev]; simp [mul_assoc]
    rw [← e]
    exact left _ _ (K.inv_mem mem) (powers _)
  obtain ⟨f,hf,pr'⟩ := pr
  obtain ⟨q,hq⟩ := pull g.val f
  have hit : ∃ u : K, ev (conj u.val) q ≠ 0 := by
    by_contra! neg
    have e := ip q neg
    rw [hq,mul_inv_cancel] at e
    exact hf e
  obtain ⟨u,hu⟩ := hit
  obtain ⟨t,ht,e⟩ := way u.val u.property
  rw [hq,e] at hu
  obtain ⟨v,hv⟩ := pr' _ (left t _ ht hb) hu
  refine ⟨⟨t⁻¹*v.val,K.mul_mem (K.inv_mem ht) v.property⟩,?_⟩
  have eq (a b : Mˣ) : conj (a*b) = fun i => a.val * conj b i * (↑(a⁻¹) : M) := by
    simp only [conj, mul_inv_rev, Units.val_mul, mul_assoc]
  change conj (t⁻¹ * v.val) = conj g.val
  rw [eq,hv,← eq, inv_mul_cancel_left]



namespace Crit1197

theorem semisimple {k : Type} [Field k] {n : ℕ} (R : Subalgebra k (Matrix (Fin n) (Fin n) k))
    (hn : ∀ x ∈ R, (∀ y ∈ R, Matrix.trace (x * y) = 0) → x = 0) : IsSemisimpleRing R := by
  have : IsArtinianRing R := isArtinian_of_tower k inferInstance
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  apply Subtype.ext
  refine hn _ x.property (fun y hy => ?_)
  rw [Matrix.trace_mul_comm]
  let z : R := ⟨y,hy⟩
  have hz : z*x ∈ Ring.jacobson R := Ideal.mul_mem_left _ _ hx
  obtain ⟨d,hd⟩ := IsArtinianRing.isNilpotent_jacobson R
  have u := Ideal.pow_mem_pow hz d
  rw [hd] at u
  have nil : IsNilpotent (z*x) := ⟨d,u⟩
  exact (Matrix.isNilpotent_trace_of_isNilpotent (nil.map R.val)).eq_zero

theorem split {k : Type} [Field k] {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) k)
    (hn : let R := Algebra.adjoin k (Set.range A)
          ∀ x ∈ R, (∀ y ∈ R, Matrix.trace (x * y) = 0) → x = 0)
    (W : Submodule k (Fin n → k)) (hw : ∀ i, ∀ x ∈ W, Matrix.mulVec (A i) x ∈ W) :
    ∃ U : Submodule k (Fin n → k), (∀ i, ∀ x ∈ U, Matrix.mulVec (A i) x ∈ U) ∧ IsCompl W U := by
  let R := Algebra.adjoin k (Set.range A)
  let V := Fin n → k
  let ρ : R →ₐ[k] Module.End k V := Matrix.toLinAlgEquiv'.toAlgHom.comp R.val
  let modR : Module R V := Module.compHom V ρ.toRingHom
  have ssR : IsSemisimpleRing R := semisimple R hn
  have sw (a : R) (x : V) (hx : x ∈ W) : a • x ∈ W := by
    change a.val.mulVec x ∈ W
    refine Algebra.adjoin_induction (p := fun b _ => ∀ y ∈ W, Matrix.mulVec b y ∈ W)
      ?_ ?_ ?_ ?_ a.property x hx
    · rintro _ ⟨i,rfl⟩
      exact hw i
    · intro c y hy
      rw [Algebra.algebraMap_eq_smul_one,Matrix.smul_mulVec,Matrix.one_mulVec]
      exact W.smul_mem c hy
    · intro a b _ _ ha hb y hy
      rw [Matrix.add_mulVec]
      exact W.add_mem (ha y hy) (hb y hy)
    · intro a b _ _ ha hb y hy
      rw [← Matrix.mulVec_mulVec]
      exact ha _ (hb y hy)
  let P : Submodule R V := Submodule.ofLinearComb (W : Set V) ⟨0,W.zero_mem⟩ (by
    intro x hx y hy a b
    exact W.add_mem (sw a x hx) (sw b y hy))
  obtain ⟨U,hu⟩ := exists_isCompl P
  have sm (c : k) (x) (hx : x ∈ U) : c • x ∈ U := by
    have he : c • x = (algebraMap k R c) • x := by
      change c • x = ρ (algebraMap k R c) x
      rw [ρ.commutes]
      rfl
    rw [he]
    exact U.smul_mem _ hx
  let Q : Submodule k V := Submodule.ofLinearComb (U : Set V) ⟨0,U.zero_mem⟩ (by
    intro x hx y hy a b
    exact U.add_mem (sm a x hx) (sm b y hy))
  refine ⟨Q,fun i x hx =>
    U.smul_mem (⟨A i,Algebra.subset_adjoin (Set.mem_range_self i)⟩ : R) hx,?_⟩
  rw [isCompl_iff,Submodule.disjoint_def,codisjoint_iff]
  refine ⟨fun x hx hy => Submodule.disjoint_def.mp hu.disjoint x hx hy,?_⟩
  apply top_unique
  intro x _
  have hx : x ∈ P ⊔ U := by rw [hu.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨a,ha,b,hb,e⟩

end Crit1197

theorem Crit1197.all (asc : (by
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
    closedOrb H → closedOrb ⊤)) (des : (by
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
    closedOrb ⊤ → closedOrb H)) : (by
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
    (closedOrb K ↔ closedOrb ⊤) ∧
    (closedOrb ⊤ ↔
    (let R := Algebra.adjoin k (Set.range (fun i => (A i).val.val))
    ∀ x ∈ R, (∀ y ∈ R, Matrix.trace (x * y) = 0) → x = 0))) := by
  intro k _ _ _ n m M H val hc red A conj ev cl closedOrb K le norm fi kc
  have eq : closedOrb K ↔ closedOrb ⊤ := by
    constructor
    · intro ck
      exact asc k n m H hc red A (CompFwd.all k n m H hc A K le norm fi kc
        (fun g f => OrbitLift.tr g f) ck)
    intro ct
    exact CompRev.all k n m H hc A K le norm fi kc
      (fun g f => OrbitLift.tr g f)
      (OCB.main OrbitChev.prin k n m H hc A K le kc) (des k n m H hc red A ct)
  refine ⟨eq,fun ct => Assemble1183.all asc k n m H hc red A K le norm fi kc (eq.mpr ct),?_⟩
  intro hn B hb
  obtain ⟨g,hg⟩ := SemTrace.closed_of_split k n m (fun i => (A i).val.val)
    (Crit1197.split _ hn) B (fun f hf => hb f (fun x => hf x.val))
  exact ⟨⟨g,Subgroup.mem_top _⟩,hg⟩
