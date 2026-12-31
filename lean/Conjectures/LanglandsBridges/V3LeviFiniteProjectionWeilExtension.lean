import Mathlib

import Conjectures.LanglandsBridges.WeilGeometricNormalizationPurity.Eigenvalues
import Conjectures.LanglandsBridges.WeilGeometricNormalizationPurity.Extension

/- The two verified WeilGeometricNormalizationPurity modules (Apache-2.0)
   provide the geometric compactness criterion and the extension theorem. -/

lemma powerProjection {k W J H : Type} [Field k] [Group W] [Group J] [Group H]
    (σ : W →* J) (q : J →* H) (n : ℕ) (A : J →* Matrix (Fin n) (Fin n) k)
    (eqs : Set (MvPolynomial (Bool × Fin n × Fin n) k)) :
    let pts := fun x : J => fun t : Bool × Fin n × Fin n =>
      if t.1 then A x t.2.1 t.2.2 else A (x⁻¹) t.2.1 t.2.2
    let B := Set.range (q.comp σ)
    (∀ P : MvPolynomial (Bool × Fin n × Fin n) k,
      (∀ w, MvPolynomial.eval (pts (σ w)) P = 0) → ∀ j, MvPolynomial.eval (pts j) P = 0) →
    (∀ j, q j = 1 ↔ ∀ P ∈ eqs, MvPolynomial.eval (pts j) P = 0) →
    B.Finite → ∀ j, q j ^ B.ncard = 1 := by
  classical
  intro pts B dense ker _fin
  let U (b : Bool) : Matrix (Fin n) (Fin n) (MvPolynomial (Bool × Fin n × Fin n) k) :=
    Matrix.of fun i j => MvPolynomial.X (b,i,j)
  let V := fun t : Bool × Fin n × Fin n => (U t.1 ^ B.ncard) t.2.1 t.2.2
  have power (x : J) (b : Bool) :
      (MvPolynomial.eval (pts x)).mapMatrix (U b ^ B.ncard) =
        (if b then A x else A (x⁻¹)) ^ B.ncard := by
    rw [map_pow]
    congr 1
    ext i j
    cases b <;> simp [U,RingHom.mapMatrix_apply,pts]
  have sub (x : J) (P : MvPolynomial (Bool × Fin n × Fin n) k) :
      MvPolynomial.eval (pts x) (MvPolynomial.bind₁ V P) =
        MvPolynomial.eval (pts (x ^ B.ncard)) P := by
    change MvPolynomial.aeval (pts x) (MvPolynomial.bind₁ V P) =
      MvPolynomial.aeval (pts (x ^ B.ncard)) P
    rw [MvPolynomial.aeval_bind₁]
    congr 2
    funext t
    change (MvPolynomial.eval (pts x)).mapMatrix (U t.1 ^ B.ncard) t.2.1 t.2.2 = _
    rw [power]
    rcases t with ⟨b,i,j⟩
    cases b <;> simp [pts,←inv_pow,map_pow]
  intro j
  rw [←map_pow,ker]
  intro P hP
  rw [←sub]
  refine dense _ (fun w => ?_) j
  rw [sub]
  apply (ker _).mp _ P hP
  rw [map_pow]
  let z : (q.comp σ).range := ⟨q (σ w),w,rfl⟩
  have h : z ^ Nat.card (q.comp σ).range = 1 := pow_card_eq_one'
  have card : Nat.card (q.comp σ).range = B.ncard := Nat.card_coe_set_eq B
  rw [card] at h
  exact congrArg (fun y : (q.comp σ).range => (y:H)) h

lemma leviExponent {J H D : Type} [Group J] [Group H] [CommGroup D]
    (q : J →* H) (C : Subgroup J) (b : ℕ) (hq : ∀ j, q j ^ b = 1)
    (_fz : Finite ↥(Subgroup.center J ⊓ q.ker : Subgroup J)) (cn : C.Normal)
    (cf : C.FiniteIndex)
    (cc : ∀ x : C, ∃ z : Subgroup.center C, x * (z : C)⁻¹ ∈ commutator C)
    (χ : J →* D) (j : J) :
    χ j ^ (C.index ^ 2 * b * Nat.card ↥(Subgroup.center J ⊓ q.ker : Subgroup J)) = 1 := by
  classical
  let x : C := ⟨j^C.index,C.pow_index_mem j⟩
  obtain ⟨z,hz⟩ := cc x
  let ι := C.subtype.comp (Subgroup.center C).subtype
  have zx : χ (ι z) = χ j ^ C.index := by
    have h := Group.Abelianization.commutator_le_ker (χ.comp C.subtype) hz
    rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at h
    rw [←map_pow]
    exact h.symm
  let A : J → MulAut (Subgroup.center C) :=
    fun g => Subgroup.centerCongr (MulAut.conjNormal (H:=C) g)
  have act (g : J) (u : Subgroup.center C) : ι (A g u) = g * ι u * g⁻¹ :=
    MulAut.conjNormal_apply g (u : C)
  have well (g h : J) (e : (g : J ⧸ C) = (h : J ⧸ C)) : A g z = A h z := by
    have t : g⁻¹*h ∈ C := QuotientGroup.eq.mp e
    have u : g⁻¹*h*ι z = ι z*(g⁻¹*h) :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property ⟨g⁻¹*h,t⟩)
    apply Subtype.ext
    apply Subtype.ext
    change ι (A g z) = ι (A h z)
    rw [act,act]
    calc
      _ = g * (ι z * (g⁻¹*h)) * h⁻¹ := by group
      _ = _ := by rw [←u];group
  choose o ho using (show ∀ y : J ⧸ C, ∃ g : J, (g : J ⧸ C) = y from QuotientGroup.mk_surjective)
  let r : J ⧸ C → Subgroup.center C := fun y => A (o y) z
  let : Fintype (J ⧸ C) := Subgroup.fintypeQuotientOfFiniteIndex
  let : CommGroup (Subgroup.center C) :=
    { (inferInstance : Group (Subgroup.center C)) with
      mul_comm := fun u v => Subtype.ext (Subgroup.mem_center_iff.mp v.property u.val) }
  let p := ∏ y, r y
  have cen : ι p ∈ Subgroup.center J := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have fixed : A g p = p := by
      unfold p
      rw [map_prod]
      refine Eq.trans ?_ (Equiv.prod_comp (Equiv.mulLeft (g : J ⧸ C)) r)
      apply Finset.prod_congr rfl
      intro y _
      change A g (A (o y) z) = A (o ((g : J ⧸ C)*y)) z
      rw [← well (g * o y) (o ((g : J ⧸ C)*y)) (by rw [ho,QuotientGroup.mk_mul,ho])]
      apply Subtype.ext
      apply Subtype.ext
      change ι (A g (A (o y) z)) = ι (A (g*o y) z)
      rw [act,act,act]
      group
    have e := act g p
    rw [fixed] at e
    exact mul_inv_eq_iff_eq_mul.mp e.symm
  have cp : χ (ι p) = χ j ^ (C.index ^ 2) := by
    have single (y : J ⧸ C) : (χ.comp ι) (r y) = χ j ^ C.index := by
      change χ (ι (A (o y) z)) = _
      rw [act,map_mul,map_mul,map_inv,zx,mul_comm (χ (o y)),mul_inv_cancel_right]
    change (χ.comp ι) (∏ y, r y) = _
    rw [map_prod]
    simp only [single,Finset.prod_const,Finset.card_univ]
    rw [←Nat.card_eq_fintype_card,←C.index_eq_card,←pow_mul,pow_two]
  let Z := (Subgroup.center J ⊓ q.ker : Subgroup J)
  have m : ι p ^ b ∈ Z := ⟨(Subgroup.center J).pow_mem cen b,
    MonoidHom.mem_ker.mpr (by rw [map_pow,hq])⟩
  have w : (ι p ^ b) ^ Nat.card Z = 1 :=
    congrArg (fun t : Z => (t:J)) (show (⟨ι p ^ b,m⟩ : Z) ^ Nat.card Z = 1 from pow_card_eq_one')
  rw [pow_mul,pow_mul,←cp,←map_pow,←map_pow,w,map_one]

lemma leviDet {k W J : Type} [Field k] [Group W] [Group J] (σ : W →* J) (n : ℕ)
    (A : J →* Matrix (Fin n) (Fin n) k) (e : ℕ) :
    let pts := fun x : J => fun t : Bool × Fin n × Fin n =>
      if t.1 then A x t.2.1 t.2.2 else A (x⁻¹) t.2.1 t.2.2
    (∀ P : MvPolynomial (Bool × Fin n × Fin n) k,
      (∀ w, MvPolynomial.eval (pts (σ w)) P = 0) → ∀ j, MvPolynomial.eval (pts j) P = 0) →
    (∀ χ : J →* kˣ, ∀ j : J, χ j ^ e = 1) →
    ∀ m : ℕ, ∀ r : W →* Matrix (Fin m) (Fin m) k,
      ∀ i : Matrix (Fin n) (Fin m) k, Function.Injective i.mulVec →
      (∀ w, i * r w = A (σ w) * i) → ∀ w, (r w).det ^ e = 1 := by
  intro pts dense chars m r i inj intertwine
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' i)
    (LinearMap.ker_eq_bot.mpr inj)
  let L := LinearMap.toMatrix' l
  have li : L * i = 1 := by
    simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id]
      using congrArg LinearMap.toMatrix' hl
  let B := fun j : J => L * (A j * i)
  have restr (w : W) : B (σ w) = r w := by
    unfold B
    rw [←intertwine,←Matrix.mul_assoc,li,Matrix.one_mul]
  have extn (j : J) : i * B j = A j * i := by
    let R := MvPolynomial (Bool × Fin n × Fin n) k
    let X : Matrix (Fin n) (Fin n) R := Matrix.of fun a b => MvPolynomial.X (true,a,b)
    let C : k →+* R := MvPolynomial.C
    let D := i.map C * (L.map C * (X * i.map C))
    let F := X * i.map C
    let E := fun j : J => MvPolynomial.eval (pts j)
    have mm {s t : ℕ} (U : Matrix (Fin s) (Fin t) k) (x : J) :
        (U.map C).map (E x) = U := by
      ext a b
      exact MvPolynomial.eval_C (f:=pts x) (U a b)
    have mx (x : J) : X.map (E x) = A x := by
      ext a b
      simp [X,E,pts]
    have ed (x : J) (a : Fin n) (b : Fin m) :
        E x (D a b - F a b) = (i * B x) a b - (A x * i) a b := by
      rw [map_sub]
      change (D.map (E x)) a b - (F.map (E x)) a b = _
      unfold D F B
      rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,mm,mm,mx]
    ext a b
    apply sub_eq_zero.mp
    rw [←ed]
    apply dense
    intro w
    rw [ed,restr,intertwine,sub_self]
  let τ : J →* Matrix (Fin m) (Fin m) k := {
    toFun := B
    map_one' := by simp [B,li]
    map_mul' := by
      intro x y
      change L * (A (x*y) * i) = L * (A x * i) * B y
      rw [map_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc (A x),extn] }
  let δ : J →* k := Matrix.detMonoidHom.comp τ
  intro w
  have h := congrArg (fun u : kˣ => (u:k)) (chars δ.toHomUnits (σ w))
  change (B (σ w)).det ^ e = 1 at h
  rwa [restr] at h

theorem Conjectures.LanglandsBridges.V3LeviFiniteProjectionWeilExtension : (by
  classical
  exact
    ∀ (k : Type) [NontriviallyNormedField k] [CharZero k] [IsAlgClosed k]
      (Γ J H : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [T2Space Γ]
      [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
      [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      (W : Subgroup Γ) (φ : W) (d : W →* Multiplicative ℤ) (σ : W →* J)
      (q : J →* H) (C : Subgroup J) (n : ℕ) (A : J →* Matrix (Fin n) (Fin n) k)
      (K : Subfield k) (eqs : Set (MvPolynomial (Bool × Fin n × Fin n) k)),
    let pts := fun x : J => fun t : Bool × Fin n × Fin n =>
      if t.1 then A x t.2.1 t.2.2 else A (x⁻¹) t.2.1 t.2.2
    let B := Set.range (q.comp σ)
    let Z := (Subgroup.center J ⊓ q.ker : Subgroup J)
    let e := C.index ^ 2 * B.ncard * Nat.card Z
    Dense (W : Set Γ) → d φ = Multiplicative.ofAdd 1 →
    IsClosed (W.subtype '' (d.ker : Set W)) →
    (∀ m : ℕ, 0 < m → ∃ U : Set Γ, IsOpen U ∧ 1 ∈ U ∧
      ∀ w : W, (w : Γ) ∈ U → (m : ℤ) ∣ (d w).toAdd) →
    ContinuousOn σ (d.ker : Set W) →
    (∀ x y : k, ‖x + y‖ ≤ max ‖x‖ ‖y‖) →
    IsClosed (K : Set k) → (∀ t : ℝ, IsCompact {x : k | x ∈ K ∧ ‖x‖ ≤ t}) →
    Topology.IsClosedEmbedding pts → (∀ w a, pts (σ w) a ∈ K) →
    (∀ P : MvPolynomial (Bool × Fin n × Fin n) k,
      (∀ w, MvPolynomial.eval (pts (σ w)) P = 0) → ∀ j, MvPolynomial.eval (pts j) P = 0) →
    Continuous q → (∀ j, q j = 1 ↔ ∀ P ∈ eqs, MvPolynomial.eval (pts j) P = 0) →
    B.Finite → Finite Z → C.Normal → C.FiniteIndex →
    (∀ x : C, ∃ z : Subgroup.center C, x * (z : C)⁻¹ ∈ commutator C) →
    0 < e ∧ (∀ χ : J →* kˣ, ∀ j : J, χ j ^ e = 1) ∧
    (∀ m : ℕ, ∀ r : W →* Matrix (Fin m) (Fin m) k,
      ∀ i : Matrix (Fin n) (Fin m) k, Function.Injective i.mulVec →
      (∀ w, i * r w = A (σ w) * i) → ∀ w, (r w).det ^ e = 1) ∧
    (∀ w x, (A (σ w)).charpoly.eval x = 0 → ‖x‖ = 1) ∧
    ∃! τ : Γ →* J, Continuous τ ∧ (∀ w : W, τ (w : Γ) = σ w) ∧
      (∀ g a, pts (τ g) a ∈ K) ∧ Set.range (q.comp τ) = B ∧
      ∀ (L : Type) [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
        (i : J →* L), Continuous i →
          Subgroup.centralizer (Set.range (i.comp τ)) = Subgroup.centralizer (Set.range (i.comp σ))) := by
  classical
  intro k _ _ _ Γ J H _ _ _ _ _ _ _ _ _ _ _ _ _ _ W φ d σ q C n A K eqs pts B Z e
    hW hd hk hn hc hna hK hball hemb hpts dense hq ker fB fZ cn cf cc
  have powq := powerProjection σ q n A eqs dense ker fB
  have pb : 0 < B.ncard := (Set.ncard_pos fB).mpr (Set.range_nonempty _)
  have pz : 0 < Nat.card Z := Nat.card_pos
  have pe : 0 < e := Nat.mul_pos (Nat.mul_pos (pow_pos C.index_pos _) pb) pz
  have chars : ∀ χ : J →* kˣ, ∀ j : J, χ j ^ e = 1 :=
    leviExponent q C B.ncard powq fZ cn cf cc
  have det := leviDet σ n A e dense chars
  let δ := fun w : W => (d w).toAdd
  have add (u v : W) : δ (u*v) = δ u+δ v := by simp [δ]
  have closed : IsClosed {g : Γ | ∃ x : W, δ x=0 ∧ (x : Γ)=g} := hk
  have compact := WeilNormalization.degree_kernel_compact W δ closed
  have ca : Continuous A := WeilNormalization.alg_continuous hemb.continuous
    (WeilNormalization.alg_self A)
  have cR : ContinuousOn (A.comp σ) {w : W | δ w=0} :=
    ca.comp_continuousOn hc
  have unit (w : W) (x : k) (hx : (A (σ w)).charpoly.eval x = 0) : ‖x‖ = 1 :=
    WeilNormalization.unit_of_geometric_compact (A.comp σ) δ add
      (compact.image_of_continuousOn cR) (fun m r i hi h => ⟨e,pe,det m r i hi h⟩) w x hx
  refine ⟨pe,chars,det,unit,?_⟩
  obtain ⟨τ,ct,⟨_,coeff⟩,ext⟩ := WeilNormalization.extend_sigma W φ δ σ A (fun _ => K)
    hW add (by simp [δ,hd]) closed hn hc hemb hna (fun _ => ⟨hK,hball⟩) ⟨0,hpts⟩ (unit φ)
  have unique (f : Γ →* J) (cont : Continuous f) (hf : ∀ w : W, f (w : Γ) = σ w) :
      f = τ := by
    apply MonoidHom.ext
    intro g
    apply closure_minimal (t := {g : Γ | f g = τ g}) _ (isClosed_eq cont ct) (hW g)
    intro a ha
    exact (hf ⟨a,ha⟩).trans (ext ⟨a,ha⟩).symm
  refine ⟨τ,⟨ct,ext,coeff,?_,?_⟩,fun f h => unique f h.1 h.2.1⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨g,rfl⟩
      have cl : IsClosed {g : Γ | q (τ g) ∈ B} := fB.isClosed.preimage (hq.comp ct)
      apply closure_minimal _ cl (hW g)
      intro a ha
      exact ⟨⟨a,ha⟩,congrArg q (ext ⟨a,ha⟩).symm⟩
    rintro _ ⟨w,rfl⟩
    exact ⟨w.val,congrArg q (ext w)⟩
  intro L _ _ _ _ i ci
  apply SetLike.ext
  intro x
  rw [Subgroup.mem_centralizer_iff,Subgroup.mem_centralizer_iff]
  constructor
  · rintro h _ ⟨w,rfl⟩
    exact h _ ⟨w.val,congrArg i (ext w)⟩
  rintro h _ ⟨g,rfl⟩
  have cl : IsClosed {a : Γ | i (τ a)*x=x*i (τ a)} :=
    isClosed_eq ((ci.comp ct).mul continuous_const) (continuous_const.mul (ci.comp ct))
  apply closure_minimal _ cl (hW g)
  intro a ha
  exact h _ ⟨⟨a,ha⟩,congrArg i (ext ⟨a,ha⟩).symm⟩
