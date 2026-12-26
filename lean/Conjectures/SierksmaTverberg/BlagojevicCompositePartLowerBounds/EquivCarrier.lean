import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.Common

/-!
# Equivariant acyclic carriers, spherical-cap cones, and Alexander-Whitney lifts

Part 1 of Wave-1 Module 4 for `BlagojevicCompositePartLowerBounds`:
1. Zero-quotient free-orbit extension `equivExtend`, `barEquivExtend`,
   `exists_equiv_acyclic_carrier_map`, and `exists_equiv_null_homotopy_ord` (for all `n <= M`).
2. `SingContractible`, monotone spherical-cap union `sphericalCapUnion_singContractible`,
   `sphericalCap_singContractible`, and `exists_equiv_cap_homotopy_sing` (for all `n <= M`).
3. Alexander-Whitney diagonal lifts `liftMap`, Koszul-signed `liftHomotopy`,
   `liftMap_comm_diff`, and `liftHomotopy_eq`.
-/

noncomputable section
open scoped BigOperators Classical

namespace BlagojevicTverberg

/-! ### Section 1: Zero-quotient equivariant extension and acyclic carriers on `OrdChain` -/

/-- Left-only `G`-action on `TensorChain p G C n` (acts on `BarTuple`, fixes right factor). -/
def tensorActionLeft (p : ℕ) (G : Type*) [Add G] {C : ℕ → Type*} (n : ℕ) (g : G) :
    TensorChain p G C n →ₗ[ZMod p] TensorChain p G C n :=
  tensorAction p G (fun _ _ s => s) n g

lemma tensorActionLeft_single (p : ℕ) (G : Type*) [Add G] {C : ℕ → Type*} (n : ℕ) (g : G)
    (b : TensorBasis G C n) :
    tensorActionLeft p G n g (Finsupp.single b 1) =
      Finsupp.single ⟨b.1, (barTupleShift g b.2.1, b.2.2)⟩ (1 : ZMod p) := by
  simp [tensorActionLeft, tensorAction]

lemma tensorActionLeft_tensorSingleAt (p : ℕ) (G : Type*) [Add G] {C : ℕ → Type*}
    {a b n : ℕ} (h : a + b = n) (g : G) (t : BarTuple G a) (s : C b) :
    tensorActionLeft p G n g (tensorSingleAt p G h t s) =
      tensorSingleAt p G h (barTupleShift g t) s := by
  simp [tensorSingleAt, tensorActionLeft, tensorAction]

lemma tensorActionLeft_tensorProdAt (p : ℕ) (G : Type*) [Add G] {C : ℕ → Type*}
    {a b n : ℕ} (h : a + b = n) (g : G) (x : BarChain p G a) (y : C b →₀ ZMod p) :
    tensorActionLeft p G n g (tensorProdAt p G h x y) =
      tensorProdAt p G h (barAction p a g x) y := by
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
      simp only [map_smul, LinearMap.smul_apply, tensorProdAt_single,
        tensorActionLeft_tensorSingleAt, barAction, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]

lemma tensorActionLeft_comp_tensorDiff (p : ℕ) (G : Type*) [Add G] {C : ℕ → Type*}
    (cDiff : ∀ k, (C (k + 1) →₀ ZMod p) →ₗ[ZMod p] (C k →₀ ZMod p)) (n : ℕ) (g : G) :
    (tensorActionLeft p G n g).comp (tensorDiff p G cDiff n) =
      (tensorDiff p G cDiff n).comp (tensorActionLeft p G (n + 1) g) := by
  apply Finsupp.lhom_ext'
  rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G C (n + 1)) =
      tensorProdAt p G (by omega : a + (n + 1 - a) = n + 1)
        (Finsupp.single t 1) (Finsupp.single s 1) := by
    simp [tensorProdAt_single, tensorSingleAt]
  rw [heq]
  have hmain : ∀ (b : ℕ) (hab : a + b = n + 1) (s' : C b),
      tensorActionLeft p G n g (tensorDiff p G cDiff n
        (tensorProdAt p G hab (Finsupp.single t 1) (Finsupp.single s' 1))) =
      tensorDiff p G cDiff n (tensorActionLeft p G (n + 1) g
        (tensorProdAt p G hab (Finsupp.single t 1) (Finsupp.single s' 1))) := by
    intro b hab s'
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b1 =>
        rw [tensorDiff_tensorProdAt_zero_succ, tensorActionLeft_tensorProdAt,
          tensorActionLeft_tensorProdAt, tensorDiff_tensorProdAt_zero_succ]
    | succ a1 =>
      have hb := congrFun (congrArg DFunLike.coe (barAction_comp_barDiff p a1 g)) (Finsupp.single t 1)
      simp only [LinearMap.comp_apply] at hb
      cases b with
      | zero =>
        rw [tensorDiff_tensorProdAt_succ_zero, tensorActionLeft_tensorProdAt,
          tensorActionLeft_tensorProdAt, tensorDiff_tensorProdAt_succ_zero, hb]
      | succ b1 =>
        rw [tensorDiff_tensorProdAt_succ_succ, map_add, map_smul,
          tensorActionLeft_tensorProdAt, tensorActionLeft_tensorProdAt,
          tensorActionLeft_tensorProdAt, tensorDiff_tensorProdAt_succ_succ, hb]
  exact hmain (n + 1 - a) (by omega) s

lemma barTupleShift_zero {G : Type*} [AddCommGroup G] {k : ℕ} (t : BarTuple G k) :
    barTupleShift (0 : G) t = t := by
  funext i; simp [barTupleShift]

lemma barTupleShift_canon_zero {G : Type*} [AddCommGroup G] {k : ℕ} (t : BarTuple G k) :
    barTupleShift (-t 0) t 0 = 0 := by
  simp [barTupleShift]

lemma barTupleShift_canon_inv {G : Type*} [AddCommGroup G] {k : ℕ} (g : G) (t : BarTuple G k) :
    barTupleShift (-(g + t 0)) (barTupleShift g t) = barTupleShift (-t 0) t := by
  funext i; simp only [barTupleShift]; abel

lemma barTupleShift_recover {G : Type*} [AddCommGroup G] {k : ℕ} (t : BarTuple G k) :
    barTupleShift (t 0) (barTupleShift (-t 0) t) = t := by
  funext i; simp only [barTupleShift]; abel

/-- Zero-quotient free-orbit extension on `TensorChain p G C n`. -/
def equivExtend {p : ℕ} {G : Type*} [AddCommGroup G] {C : ℕ → Type*} {M : Type*}
    [AddCommMonoid M] [Module (ZMod p) M]
    (act : G → M →ₗ[ZMod p] M) {n : ℕ}
    (f0 : TensorBasis G C n → M) : TensorChain p G C n →ₗ[ZMod p] M :=
  Finsupp.linearCombination (ZMod p) fun ⟨a, (t, s)⟩ =>
    act (t 0) (f0 ⟨a, (barTupleShift (-t 0) t, s)⟩)

lemma equivExtend_single {p : ℕ} {G : Type*} [AddCommGroup G] {C : ℕ → Type*} {M : Type*}
    [AddCommMonoid M] [Module (ZMod p) M]
    (act : G → M →ₗ[ZMod p] M) {n : ℕ} (f0 : TensorBasis G C n → M) (b : TensorBasis G C n) :
    equivExtend act f0 (Finsupp.single b 1) =
      act (b.2.1 0) (f0 ⟨b.1, (barTupleShift (-b.2.1 0) b.2.1, b.2.2)⟩) := by
  simp [equivExtend]

lemma equivExtend_single_zero {p : ℕ} {G : Type*} [AddCommGroup G] {C : ℕ → Type*} {M : Type*}
    [AddCommMonoid M] [Module (ZMod p) M]
    (act : G → M →ₗ[ZMod p] M) (h0 : act 0 = LinearMap.id) {n : ℕ}
    (f0 : TensorBasis G C n → M) (b : TensorBasis G C n) (hb : b.2.1 0 = 0) :
    equivExtend act f0 (Finsupp.single b 1) = f0 b := by
  rw [equivExtend_single, hb, h0, LinearMap.id_apply, neg_zero, barTupleShift_zero]

lemma equivExtend_equiv {p : ℕ} {G : Type*} [AddCommGroup G] {C : ℕ → Type*} {M : Type*}
    [AddCommMonoid M] [Module (ZMod p) M]
    (act : G → M →ₗ[ZMod p] M) (hadd : ∀ g1 g2, act (g1 + g2) = (act g1).comp (act g2)) {n : ℕ}
    (f0 : TensorBasis G C n → M) (g : G) :
    (equivExtend act f0).comp (tensorActionLeft p G n g) = (act g).comp (equivExtend act f0) := by
  apply Finsupp.lhom_ext'; intro b; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, tensorActionLeft_single, equivExtend_single]
  change act (g + b.2.1 0)
      (f0 ⟨b.1, (barTupleShift (-(g + b.2.1 0)) (barTupleShift g b.2.1), b.2.2)⟩) =
    act g (act (b.2.1 0) (f0 ⟨b.1, (barTupleShift (-b.2.1 0) b.2.1, b.2.2)⟩))
  rw [barTupleShift_canon_inv, hadd, LinearMap.comp_apply]

/-- Zero-quotient free-orbit extension on `BarChain p G n`. -/
def barEquivExtend {p : ℕ} {G : Type*} [AddCommGroup G] {M : Type*}
    [AddCommMonoid M] [Module (ZMod p) M]
    (act : G → M →ₗ[ZMod p] M) {n : ℕ} (f0 : BarTuple G n → M) : BarChain p G n →ₗ[ZMod p] M :=
  Finsupp.linearCombination (ZMod p) fun t => act (t 0) (f0 (barTupleShift (-t 0) t))

lemma barEquivExtend_single {p : ℕ} {G : Type*} [AddCommGroup G] {M : Type*}
    [AddCommMonoid M] [Module (ZMod p) M]
    (act : G → M →ₗ[ZMod p] M) {n : ℕ} (f0 : BarTuple G n → M) (t : BarTuple G n) :
    barEquivExtend act f0 (Finsupp.single t 1) = act (t 0) (f0 (barTupleShift (-t 0) t)) := by
  simp [barEquivExtend]

lemma barEquivExtend_single_zero {p : ℕ} {G : Type*} [AddCommGroup G] {M : Type*}
    [AddCommMonoid M] [Module (ZMod p) M]
    (act : G → M →ₗ[ZMod p] M) (h0 : act 0 = LinearMap.id) {n : ℕ}
    (f0 : BarTuple G n → M) (t : BarTuple G n) (ht : t 0 = 0) :
    barEquivExtend act f0 (Finsupp.single t 1) = f0 t := by
  rw [barEquivExtend_single, ht, h0, LinearMap.id_apply, neg_zero, barTupleShift_zero]

lemma barEquivExtend_equiv {p : ℕ} {G : Type*} [AddCommGroup G] {M : Type*}
    [AddCommMonoid M] [Module (ZMod p) M]
    (act : G → M →ₗ[ZMod p] M) (hadd : ∀ g1 g2, act (g1 + g2) = (act g1).comp (act g2)) {n : ℕ}
    (f0 : BarTuple G n → M) (g : G) :
    (barEquivExtend act f0).comp (barAction p n g) = (act g).comp (barEquivExtend act f0) := by
  apply Finsupp.lhom_ext'; intro t; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, barAction, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, barEquivExtend_single]
  change act (g + t 0) (f0 (barTupleShift (-(g + t 0)) (barTupleShift g t))) =
    act g (act (t 0) (f0 (barTupleShift (-t 0) t)))
  rw [barTupleShift_canon_inv, hadd, LinearMap.comp_apply]

/-! ### Action and support lemmas for `OrdChain` and `SingChain` -/

lemma ordAction_zero (p : ℕ) {G W : Type*} [AddCommGroup G] [AddAction G W] (k : ℕ) :
    ordAction p (G := G) (V := W) k 0 = LinearMap.id := by
  apply Finsupp.lhom_ext'; intro t; apply LinearMap.ext_ring; simp [ordAction, zero_vadd]

lemma ordAction_add (p : ℕ) {G W : Type*} [AddCommGroup G] [AddAction G W] (k : ℕ) (g1 g2 : G) :
    ordAction p (G := G) (V := W) k (g1 + g2) = (ordAction p k g1).comp (ordAction p k g2) := by
  apply Finsupp.lhom_ext'; intro t; apply LinearMap.ext_ring; simp [ordAction, add_vadd]

private lemma mem_support_finset_sum {ι α R : Type*} [DecidableEq α] [Semiring R]
    {I : Finset ι} {f : ι → α →₀ R} {x : α} (hx : x ∈ (∑ i ∈ I, f i).support) :
    ∃ i ∈ I, x ∈ (f i).support := by
  induction I using Finset.induction_on with
  | empty => simp at hx
  | insert a I ha ih =>
    rw [Finset.sum_insert ha] at hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self _ _, h1⟩
    · obtain ⟨i, hi, hix⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hix⟩

lemma ordChainIn_ordAction {p : ℕ} {G W : Type*} [AddCommGroup G] [AddAction G W]
    {L : SimpComplex W} (hL : L.IsInvariant (G := G)) {k : ℕ} (g : G) {c : OrdChain p W k}
    (hc : OrdChainIn L c) : OrdChainIn L (ordAction p k g c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  intro s hs
  obtain ⟨t, ht, hst⟩ := mem_support_finset_sum hs
  simp only [ordAction, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hst
  have heq : s = (fun i => g +ᵥ t i) := Finset.mem_singleton.mp (Finsupp.support_single_subset hst)
  subst heq
  simpa [OrdTupleIn, Finset.image_image, Function.comp_def] using hL g _ (hc t ht)

lemma ordChainIn_sub {p : ℕ} {W : Type*} {L : SimpComplex W} {k : ℕ}
    {c1 c2 : OrdChain p W k} (h1 : OrdChainIn L c1) (h2 : OrdChainIn L c2) :
    OrdChainIn L (c1 - c2) := by
  rw [sub_eq_add_neg, ← neg_one_smul (ZMod p) c2]
  exact ordChainIn_add h1 (ordChainIn_smul (-1) h2)

lemma ordChainIn_sum {p : ℕ} {W : Type*} {L : SimpComplex W} {k : ℕ}
    {ι : Type*} (I : Finset ι) (f : ι → OrdChain p W k)
    (hf : ∀ i ∈ I, OrdChainIn L (f i)) : OrdChainIn L (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => simpa using ordChainIn_zero L
  | insert a I ha ih =>
    rw [Finset.sum_insert ha]
    exact ordChainIn_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma singAction_zero (p : ℕ) {G X : Type*} [TopologicalSpace X] [AddCommGroup G]
    [AddAction G X] [ContinuousConstVAdd G X] (k : ℕ) :
    singAction p (G := G) (X := X) k 0 = LinearMap.id := by
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  have hsh : singSimplexShift (0 : G) s = s := by ext w; simp [singSimplexShift, zero_vadd]
  simp [singAction, hsh]

lemma singAction_add (p : ℕ) {G X : Type*} [TopologicalSpace X] [AddCommGroup G]
    [AddAction G X] [ContinuousConstVAdd G X] (k : ℕ) (g1 g2 : G) :
    singAction p (G := G) (X := X) k (g1 + g2) = (singAction p k g1).comp (singAction p k g2) := by
  apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext_ring
  have hsh : singSimplexShift (g1 + g2) s = singSimplexShift g1 (singSimplexShift g2 s) := by
    ext w; simp [singSimplexShift, add_vadd]
  simp [singAction, hsh]

lemma singChainIn_zero {p : ℕ} {X : Type*} [TopologicalSpace X] (S : Set X) {k : ℕ} :
    SingChainIn (p := p) S (0 : SingChain p X k) := by
  intro s hs; simp at hs

lemma singChainIn_add {p : ℕ} {X : Type*} [TopologicalSpace X] {S : Set X} {k : ℕ}
    {c1 c2 : SingChain p X k} (h1 : SingChainIn S c1) (h2 : SingChainIn S c2) :
    SingChainIn S (c1 + c2) := by
  intro s hs
  rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
  · exact h1 s h
  · exact h2 s h

lemma singChainIn_smul {p : ℕ} {X : Type*} [TopologicalSpace X] {S : Set X} {k : ℕ}
    (a : ZMod p) {c : SingChain p X k} (hc : SingChainIn S c) : SingChainIn S (a • c) :=
  fun s hs => hc s (Finsupp.support_smul hs)

lemma singChainIn_sub {p : ℕ} {X : Type*} [TopologicalSpace X] {S : Set X} {k : ℕ}
    {c1 c2 : SingChain p X k} (h1 : SingChainIn S c1) (h2 : SingChainIn S c2) :
    SingChainIn S (c1 - c2) := by
  rw [sub_eq_add_neg, ← neg_one_smul (ZMod p) c2]
  exact singChainIn_add h1 (singChainIn_smul (-1) h2)

lemma singChainIn_single {p : ℕ} {X : Type*} [TopologicalSpace X] {S : Set X} {k : ℕ}
    {s : SingSimplex k X} (hs : SingSimplexIn S s) (a : ZMod p) :
    SingChainIn S (Finsupp.single s a : SingChain p X k) := by
  intro τ hτ
  exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)) ▸ hs

lemma singChainIn_mono {p : ℕ} {X : Type*} [TopologicalSpace X] {S1 S2 : Set X} {k : ℕ}
    (h12 : S1 ⊆ S2) {c : SingChain p X k} (hc : SingChainIn S1 c) : SingChainIn S2 c :=
  fun s hs => (hc s hs).trans h12

lemma singChainIn_singAction {p : ℕ} {G X : Type*} [TopologicalSpace X] [AddCommGroup G]
    [AddAction G X] [ContinuousConstVAdd G X] {S : Set X}
    (hS : ∀ (g : G) x, x ∈ S → g +ᵥ x ∈ S) {k : ℕ} (g : G) {c : SingChain p X k}
    (hc : SingChainIn S c) : SingChainIn S (singAction p k g c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  intro τ hτ
  obtain ⟨s, hs, hsτ⟩ := mem_support_finset_sum hτ
  simp only [singAction, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hsτ
  have heq : τ = singSimplexShift g s := Finset.mem_singleton.mp (Finsupp.support_single_subset hsτ)
  subst heq
  rintro _ ⟨w, rfl⟩
  exact hS g (s w) (hc s hs ⟨w, rfl⟩)

lemma singChainIn_sum {p : ℕ} {X : Type*} [TopologicalSpace X] {S : Set X} {k : ℕ}
    {ι : Type*} (I : Finset ι) (f : ι → SingChain p X k)
    (hf : ∀ i ∈ I, SingChainIn S (f i)) : SingChainIn S (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => simpa using singChainIn_zero S
  | insert a I ha ih =>
    rw [Finset.sum_insert ha]
    exact singChainIn_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Vertices of an ordered tuple `s : OrdTuple V k`. -/
def tupleVerts {V : Type*} {k : ℕ} (s : OrdTuple V k) : Finset V :=
  Finset.univ.image s

lemma tupleVerts_face_subset {V : Type*} {k : ℕ} (i : Fin (k + 2)) (s : OrdTuple V (k + 1)) :
    tupleVerts (ordFace i s) ⊆ tupleVerts s := by
  intro v hv
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image.mpr ⟨i.succAbove j, Finset.mem_univ _, rfl⟩

/-- `TensorOrdIn K z` means every basis term `(t, s)` in `z` has `OrdTupleIn K s`. -/
def TensorOrdIn {p : ℕ} {G V : Type*} (K : SimpComplex V) {n : ℕ}
    (z : TensorChain p G (OrdTuple V) n) : Prop :=
  ∀ b ∈ z.support, OrdTupleIn K b.2.2

lemma tensorOrdIn_single {p : ℕ} {G V : Type*} {K : SimpComplex V} {n : ℕ}
    {b : TensorBasis G (OrdTuple V) n} (hb : OrdTupleIn K b.2.2) (a : ZMod p) :
    TensorOrdIn K (Finsupp.single b a : TensorChain p G (OrdTuple V) n) := by
  intro x hx
  exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hx)) ▸ hb

lemma tensorOrdIn_tensorProdAt {p : ℕ} {G V : Type*} {K : SimpComplex V}
    {a b n : ℕ} (h : a + b = n) {x : BarChain p G a} {y : OrdChain p V b}
    (hy : OrdChainIn K y) : TensorOrdIn K (tensorProdAt p G h x y) := by
  intro u hu
  induction x using Finsupp.induction_linear with
  | zero => simp at hu
  | add x1 x2 ih1 ih2 =>
    rw [map_add, LinearMap.add_apply] at hu
    rcases Finset.mem_union.mp (Finsupp.support_add hu) with h1 | h2
    · exact ih1 h1
    · exact ih2 h2
  | single t c1 =>
    rw [← Finsupp.sum_single y, Finsupp.sum, map_sum] at hu
    obtain ⟨s, hs, hsu⟩ := mem_support_finset_sum hu
    rw [← mul_one c1, ← smul_eq_mul, ← Finsupp.smul_single,
      ← mul_one (y s), ← smul_eq_mul, ← Finsupp.smul_single] at hsu
    simp only [map_smul, LinearMap.smul_apply, tensorProdAt_single] at hsu
    have h1 := Finsupp.support_smul (Finsupp.support_smul hsu)
    have heq : u = ⟨⟨a, by omega⟩, (t, (show n - a = b by omega) ▸ s)⟩ :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
    subst heq
    have hb : n - a = b := by omega
    cases hb
    exact hy s hs

/-- Total augmentation on degree-0 tensor chains `(E_*(G) ⊗ C_*^{ord}(V))_0`. -/
def tensorOrdAug (p : ℕ) (G V : Type*) : TensorChain p G (OrdTuple V) 0 →ₗ[ZMod p] ZMod p :=
  Finsupp.linearCombination (ZMod p) fun _ => (1 : ZMod p)

lemma tensorOrdAug_single (p : ℕ) (G V : Type*) (b : TensorBasis G (OrdTuple V) 0) :
    tensorOrdAug p G V (Finsupp.single b 1) = 1 := by
  simp [tensorOrdAug]

lemma tensorOrdAug_comp_tensorDiff (p : ℕ) (G V : Type*) :
    (tensorOrdAug p G V).comp (tensorDiff p G (ordDiff p V) 0) = 0 := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G (OrdTuple V) 1) =
      tensorProdAt p G (by omega : a + (1 - a) = 1) (Finsupp.single t 1) (Finsupp.single s 1) := by
    simp [tensorProdAt_single, tensorSingleAt]
  rw [heq]
  have hmain : ∀ (b : ℕ) (hab : a + b = 1) (s' : OrdTuple V b),
      tensorOrdAug p G V (tensorDiff p G (ordDiff p V) 0
        (tensorProdAt p G hab (Finsupp.single t 1) (Finsupp.single s' 1))) = 0 := by
    intro b hab s'
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b1 =>
        have hb1 : b1 = 0 := by omega
        subst hb1
        rw [tensorDiff_tensorProdAt_zero_succ]
        simp [ordDiff, simpDiff_single, tensorProdAt_single, tensorSingleAt, tensorOrdAug, Fin.sum_univ_two]
    | succ a1 =>
      have ha1 : a1 = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha1
      subst hb0
      rw [tensorDiff_tensorProdAt_succ_zero]
      simp [barDiff, simpDiff_single, tensorProdAt_single, tensorSingleAt, tensorOrdAug, Fin.sum_univ_two]
  exact hmain (1 - a) (by omega) s

lemma tensorDiff_basis_verts_subset {p : ℕ} {G V : Type*} {n : ℕ}
    (b : TensorBasis G (OrdTuple V) (n + 1)) (x : TensorBasis G (OrdTuple V) n)
    (hx : x ∈ (tensorDiff p G (ordDiff p V) n (Finsupp.single b 1)).support) :
    tupleVerts x.2.2 ⊆ tupleVerts b.2.2 := by
  rcases b with ⟨⟨a, ha⟩, ⟨t, s⟩⟩
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G (OrdTuple V) (n + 1)) =
      tensorProdAt p G (by omega : a + (n + 1 - a) = n + 1)
        (Finsupp.single t 1) (Finsupp.single s 1) := by
    simp [tensorProdAt_single, tensorSingleAt]
  rw [heq] at hx
  have hmain : ∀ (b' : ℕ) (hab : a + b' = n + 1) (s' : OrdTuple V b'),
      x ∈ (tensorDiff p G (ordDiff p V) n
        (tensorProdAt p G hab (Finsupp.single t 1) (Finsupp.single s' 1))).support →
      tupleVerts x.2.2 ⊆ tupleVerts s' := by
    intro b' hab s' hx'
    have hbar : ∀ {a1 b1 : ℕ} (h1 : a1 + b1 = n) (t1 : BarTuple G (a1 + 1)) (s1 : OrdTuple V b1),
        x ∈ (tensorProdAt p G h1 (barDiff p G a1 (Finsupp.single t1 1)) (Finsupp.single s1 1)).support →
        tupleVerts x.2.2 ⊆ tupleVerts s1 := by
      intro a1 b1 h1 t1 s1 hmem
      rw [barDiff, simpDiff_single, map_sum, LinearMap.sum_apply] at hmem
      obtain ⟨i, _, hi⟩ := mem_support_finset_sum hmem
      rw [map_smul, LinearMap.smul_apply, tensorProdAt_single] at hi
      have hxe : x = ⟨⟨a1, by omega⟩, (barFace i t1, (show n - a1 = b1 by omega) ▸ s1)⟩ :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hi))
      subst hxe
      have hnb : n - a1 = b1 := by omega
      cases hnb
      exact Finset.Subset.rfl
    have hord : ∀ {a1 b1 : ℕ} (h1 : a1 + b1 = n) (t1 : BarTuple G a1) (s1 : OrdTuple V (b1 + 1)),
        x ∈ (tensorProdAt p G h1 (Finsupp.single t1 1) (ordDiff p V b1 (Finsupp.single s1 1))).support →
        tupleVerts x.2.2 ⊆ tupleVerts s1 := by
      intro a1 b1 h1 t1 s1 hmem
      rw [ordDiff, simpDiff_single, map_sum] at hmem
      obtain ⟨i, _, hi⟩ := mem_support_finset_sum hmem
      rw [map_smul, tensorProdAt_single] at hi
      have hxe : x = ⟨⟨a1, by omega⟩, (t1, (show n - a1 = b1 by omega) ▸ ordFace i s1)⟩ :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hi))
      subst hxe
      have hnb : n - a1 = b1 := by omega
      cases hnb
      exact tupleVerts_face_subset i s1
    cases a with
    | zero =>
      cases b' with
      | zero => omega
      | succ b1 => rw [tensorDiff_tensorProdAt_zero_succ] at hx'; exact hord _ t s' hx'
    | succ a1 =>
      cases b' with
      | zero => rw [tensorDiff_tensorProdAt_succ_zero] at hx'; exact hbar _ t s' hx'
      | succ b1 =>
        rw [tensorDiff_tensorProdAt_succ_succ] at hx'
        rcases Finset.mem_union.mp (Finsupp.support_add hx') with hL | hR
        · exact hbar _ t s' hL
        · exact hord _ t s' (Finsupp.support_smul hR)
  exact hmain (n + 1 - a) (by omega) s hx

lemma tensorOrdIn_tensorDiff {p : ℕ} {G V : Type*} {K : SimpComplex V} {n : ℕ}
    {z : TensorChain p G (OrdTuple V) (n + 1)} (hz : TensorOrdIn K z) :
    TensorOrdIn K (tensorDiff p G (ordDiff p V) n z) := by
  intro x hx
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum] at hx
  obtain ⟨b, hb, hbx⟩ := mem_support_finset_sum hx
  rw [← mul_one (z b), ← smul_eq_mul, ← Finsupp.smul_single, map_smul] at hbx
  exact K.down_closed (hz b hb) (tensorDiff_basis_verts_subset b x (Finsupp.support_smul hbx))
    ⟨x.2.2 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

lemma carried_ord_apply_tensorDiff {p : ℕ} {G V W : Type*} {K : SimpComplex V}
    {C : Finset V → SimpComplex W}
    (hmono : ∀ {F1 F2}, F1 ⊆ F2 → ∀ σ, (C F1).IsFace σ → (C F2).IsFace σ)
    {n m : ℕ} (F : TensorChain p G (OrdTuple V) n →ₗ[ZMod p] OrdChain p W m)
    (hF : ∀ b : TensorBasis G (OrdTuple V) n, OrdTupleIn K b.2.2 →
      OrdChainIn (C (tupleVerts b.2.2)) (F (Finsupp.single b 1)))
    (b : TensorBasis G (OrdTuple V) (n + 1)) (hb : OrdTupleIn K b.2.2) :
    OrdChainIn (C (tupleVerts b.2.2)) (F (tensorDiff p G (ordDiff p V) n (Finsupp.single b 1))) := by
  let d := tensorDiff p G (ordDiff p V) n (Finsupp.single b 1)
  change OrdChainIn (C (tupleVerts b.2.2)) (F d)
  rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
  refine ordChainIn_sum d.support _ fun x hx => ?_
  rw [← mul_one (d x), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
  have hsub := tensorDiff_basis_verts_subset b x hx
  exact ordChainIn_smul _ (ordChainIn_mono (hmono hsub)
    (hF x (K.down_closed hb hsub ⟨x.2.2 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩)))

lemma carried_sing_apply_tensorDiff {p : ℕ} {G V X : Type*} [TopologicalSpace X] {K : SimpComplex V}
    {D : Finset V → Set X} (hmono : ∀ {F1 F2}, F1 ⊆ F2 → D F1 ⊆ D F2)
    {n m : ℕ} (F : TensorChain p G (OrdTuple V) n →ₗ[ZMod p] SingChain p X m)
    (hF : ∀ b : TensorBasis G (OrdTuple V) n, OrdTupleIn K b.2.2 →
      SingChainIn (D (tupleVerts b.2.2)) (F (Finsupp.single b 1)))
    (b : TensorBasis G (OrdTuple V) (n + 1)) (hb : OrdTupleIn K b.2.2) :
    SingChainIn (D (tupleVerts b.2.2)) (F (tensorDiff p G (ordDiff p V) n (Finsupp.single b 1))) := by
  let d := tensorDiff p G (ordDiff p V) n (Finsupp.single b 1)
  change SingChainIn (D (tupleVerts b.2.2)) (F d)
  rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
  refine singChainIn_sum d.support _ fun x hx => ?_
  rw [← mul_one (d x), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
  have hsub := tensorDiff_basis_verts_subset b x hx
  exact singChainIn_smul _ (singChainIn_mono (hmono hsub)
    (hF x (K.down_closed hb hsub ⟨x.2.2 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩)))

lemma tensor_equiv_eq_on_in {p : ℕ} {G V M : Type*} [AddCommGroup G]
    [AddCommMonoid M] [Module (ZMod p) M] {K : SimpComplex V}
    (act : G → M →ₗ[ZMod p] M) {n : ℕ}
    (F1 F2 : TensorChain p G (OrdTuple V) n →ₗ[ZMod p] M)
    (h1 : ∀ g, F1.comp (tensorActionLeft p G n g) = (act g).comp F1)
    (h2 : ∀ g, F2.comp (tensorActionLeft p G n g) = (act g).comp F2)
    (h0 : ∀ b : TensorBasis G (OrdTuple V) n, b.2.1 0 = 0 → OrdTupleIn K b.2.2 →
      F1 (Finsupp.single b 1) = F2 (Finsupp.single b 1))
    {z : TensorChain p G (OrdTuple V) n} (hz : TensorOrdIn K z) :
    F1 z = F2 z := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← mul_one (z b), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]; congr 1
  let b0 : TensorBasis G (OrdTuple V) n := ⟨b.1, (barTupleShift (-b.2.1 0) b.2.1, b.2.2)⟩
  have hrec : Finsupp.single b (1 : ZMod p) =
      tensorActionLeft p G n (b.2.1 0) (Finsupp.single b0 1) := by
    rw [tensorActionLeft_single]; simp only [b0, barTupleShift_recover]
  rw [hrec]
  have e1 := congrFun (congrArg DFunLike.coe (h1 (b.2.1 0))) (Finsupp.single b0 1)
  have e2 := congrFun (congrArg DFunLike.coe (h2 (b.2.1 0))) (Finsupp.single b0 1)
  simp only [LinearMap.comp_apply] at e1 e2
  rw [e1, e2, h0 b0 (barTupleShift_canon_zero b.2.1) (hz b hb)]

/-- 1. Equivariant acyclic-carrier existence theorem on `(E_*(G) ⊗ C_*^{ord}(K))_{<= M} → C_*^{ord}(W)`. -/
theorem exists_equiv_acyclic_carrier_map {p : ℕ} {G V W : Type*}
    [AddCommGroup G] [AddAction G W]
    (K : SimpComplex V) (C : Finset V → SimpComplex W) (M : ℕ)
    (hmono : ∀ {F1 F2}, F1 ⊆ F2 → ∀ σ, (C F1).IsFace σ → (C F2).IsFace σ)
    (hinv : ∀ F, K.IsFace F → (C F).IsInvariant (G := G))
    (hvert : ∀ F, K.IsFace F → ∃ w : W, (C F).IsFace {w})
    (hacyc : ∀ F, K.IsFace F → ∀ i < M, ReducedAcyclic p (C F) i) :
    ∃ Ψ : ∀ n, TensorChain p G (OrdTuple V) n →ₗ[ZMod p] OrdChain p W n,
      (∀ n g, (Ψ n).comp (tensorActionLeft p G n g) = (ordAction p n g).comp (Ψ n)) ∧
      (∀ n ≤ M, ∀ b : TensorBasis G (OrdTuple V) n, OrdTupleIn K b.2.2 →
        OrdChainIn (C (tupleVerts b.2.2)) (Ψ n (Finsupp.single b 1))) ∧
      (∀ z : TensorChain p G (OrdTuple V) 0, TensorOrdIn K z →
        ordAug p W (Ψ 0 z) = tensorOrdAug p G V z) ∧
      (∀ n, n + 1 ≤ M → ∀ z : TensorChain p G (OrdTuple V) (n + 1), TensorOrdIn K z →
        ordDiff p W n (Ψ (n + 1) z) = Ψ n (tensorDiff p G (ordDiff p V) n z)) := by
  have hrec : ∀ m ≤ M,
      ∃ F : ∀ n ≤ m, TensorChain p G (OrdTuple V) n →ₗ[ZMod p] OrdChain p W n,
        (∀ n (hn : n ≤ m) g, (F n hn).comp (tensorActionLeft p G n g) =
          (ordAction p n g).comp (F n hn)) ∧
        (∀ n (hn : n ≤ m) (b : TensorBasis G (OrdTuple V) n), OrdTupleIn K b.2.2 →
          OrdChainIn (C (tupleVerts b.2.2)) (F n hn (Finsupp.single b 1))) ∧
        (∀ z : TensorChain p G (OrdTuple V) 0, TensorOrdIn K z →
          ordAug p W (F 0 (Nat.zero_le m) z) = tensorOrdAug p G V z) ∧
        (∀ n (hn : n + 1 ≤ m) (z : TensorChain p G (OrdTuple V) (n + 1)), TensorOrdIn K z →
          ordDiff p W n (F (n + 1) hn z) =
            F n (Nat.le_of_succ_le hn) (tensorDiff p G (ordDiff p V) n z)) := by
    intro m hm
    induction m with
    | zero =>
      let f0 : TensorBasis G (OrdTuple V) 0 → OrdChain p W 0 := fun b =>
        if hb : OrdTupleIn K b.2.2 then Finsupp.single (fun _ => Classical.choose (hvert _ hb)) 1 else 0
      let F0 := equivExtend (ordAction p (G := G) (V := W) 0) f0
      refine ⟨fun n hn => (show n = 0 by omega) ▸ F0, ?_, ?_, ?_, fun _ hn => by omega⟩
      · intro n hn g
        have h0 : n = 0 := by omega
        subst h0
        exact equivExtend_equiv _ (ordAction_add p 0) f0 g
      · intro n hn b hb
        have h0 : n = 0 := by omega
        subst h0
        rw [equivExtend_single]; apply ordChainIn_ordAction (hinv _ hb)
        simp only [f0, dif_pos hb]; apply ordChainIn_single _ 1
        have himg : (Finset.univ.image (fun _ : Fin 1 => Classical.choose (hvert _ hb))) =
            {Classical.choose (hvert _ hb)} := by ext x; simp
        simpa [OrdTupleIn, himg] using Classical.choose_spec (hvert _ hb)
      · intro z hz
        rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [← mul_one (z b), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul]; congr 1
        change ordAug p W (F0 (Finsupp.single b 1)) = tensorOrdAug p G V (Finsupp.single b 1)
        rw [equivExtend_single]
        have haug := congrFun (congrArg DFunLike.coe (ordAug_comp_ordAction p (V := W) (b.2.1 0)))
          (f0 ⟨b.1, (barTupleShift (-b.2.1 0) b.2.1, b.2.2)⟩)
        simp only [LinearMap.comp_apply] at haug
        rw [haug]; simp only [f0, dif_pos (hz b hb), ordAug, simpAug_single, tensorOrdAug_single]
    | succ m ih =>
      obtain ⟨F, hF_eq, hF_car, hF_aug, hF_diff⟩ := ih (Nat.le_of_succ_le hm)
      have hstep : ∀ b : TensorBasis G (OrdTuple V) (m + 1), OrdTupleIn K b.2.2 →
          ∃ c : OrdChain p W (m + 1),
            OrdChainIn (C (tupleVerts b.2.2)) c ∧
            ordDiff p W m c = F m le_rfl (tensorDiff p G (ordDiff p V) m (Finsupp.single b 1)) := by
        intro b hb
        let y := F m le_rfl (tensorDiff p G (ordDiff p V) m (Finsupp.single b 1))
        have hy_in := carried_ord_apply_tensorDiff hmono (F m le_rfl) (hF_car m le_rfl) b hb
        cases m with
        | zero =>
          refine hacyc _ hb 0 hm y hy_in ?_
          rw [hF_aug _ (tensorOrdIn_tensorDiff (tensorOrdIn_single hb 1))]
          simpa using congrFun (congrArg DFunLike.coe (tensorOrdAug_comp_tensorDiff p G V)) (Finsupp.single b 1)
        | succ m' =>
          refine hacyc _ hb (m' + 1) hm y hy_in ?_
          rw [hF_diff m' le_rfl _ (tensorOrdIn_tensorDiff (tensorOrdIn_single hb 1))]
          have h0 := congrFun (congrArg DFunLike.coe
            (tensorDiff_comp p G (ordDiff p V) (ordDiff_comp p V) m')) (Finsupp.single b 1)
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0; rw [h0, map_zero]
      let f0 : TensorBasis G (OrdTuple V) (m + 1) → OrdChain p W (m + 1) := fun b =>
        if hb : OrdTupleIn K b.2.2 then Classical.choose (hstep b hb) else 0
      let Fm1 := equivExtend (ordAction p (G := G) (V := W) (m + 1)) f0
      let F' : ∀ n ≤ m + 1, TensorChain p G (OrdTuple V) n →ₗ[ZMod p] OrdChain p W n :=
        fun n hn => if hnm : n ≤ m then F n hnm else (show n = m + 1 by omega) ▸ Fm1
      refine ⟨F', ?_, ?_, fun z hz => by simp only [F', dif_pos (Nat.zero_le m)]; exact hF_aug z hz, ?_⟩
      · intro n hn g
        by_cases hnm : n ≤ m
        · simp only [F', dif_pos hnm]; exact hF_eq n hnm g
        · have heq : n = m + 1 := by omega
          subst heq
          simp only [F', dif_neg (by omega : ¬ m + 1 ≤ m)]
          exact equivExtend_equiv _ (ordAction_add p (m + 1)) f0 g
      · intro n hn b hb
        by_cases hnm : n ≤ m
        · simp only [F', dif_pos hnm]; exact hF_car n hnm b hb
        · have heq : n = m + 1 := by omega
          subst heq
          simp only [F', dif_neg (by omega : ¬ m + 1 ≤ m)]
          rw [equivExtend_single]; apply ordChainIn_ordAction (hinv _ hb)
          simp only [f0, dif_pos hb]
          simpa [tupleVerts] using (Classical.choose_spec (hstep ⟨b.1, (barTupleShift (-b.2.1 0) b.2.1, b.2.2)⟩ hb)).1
      · intro n hn z hz
        by_cases hnm : n + 1 ≤ m
        · simp only [F', dif_pos hnm, dif_pos (Nat.le_of_succ_le hnm)]; exact hF_diff n hnm z hz
        · have heq : n = m := by omega
          subst n
          simp only [F', dif_neg (by omega : ¬ m + 1 ≤ m), dif_pos le_rfl]
          refine tensor_equiv_eq_on_in (ordAction p m) ((ordDiff p W m).comp Fm1)
            ((F m le_rfl).comp (tensorDiff p G (ordDiff p V) m)) ?_ ?_ ?_ hz
          · intro g
            rw [LinearMap.comp_assoc, equivExtend_equiv _ (ordAction_add p (m + 1)) f0 g,
              ← LinearMap.comp_assoc, ← ordAction_comp_ordDiff, LinearMap.comp_assoc]
          · intro g
            rw [LinearMap.comp_assoc, ← tensorActionLeft_comp_tensorDiff,
              ← LinearMap.comp_assoc, hF_eq m le_rfl g, LinearMap.comp_assoc]
          · intro b hb0 hbK
            simp only [LinearMap.comp_apply]
            rw [equivExtend_single_zero _ (ordAction_zero p (m + 1)) f0 b hb0]
            simp only [f0, dif_pos hbK]; exact (Classical.choose_spec (hstep b hbK)).2
  obtain ⟨F, hF_eq, hF_car, hF_aug, hF_diff⟩ := hrec M le_rfl
  refine ⟨fun n => if hn : n ≤ M then F n hn else 0, ?_,
    fun n hn b hb => by simp only [dif_pos hn]; exact hF_car n hn b hb,
    fun z hz => by simp only [dif_pos (Nat.zero_le M)]; exact hF_aug z hz,
    fun n hn z hz => by simp only [dif_pos hn, dif_pos (Nat.le_of_succ_le hn)]; exact hF_diff n hn z hz⟩
  intro n g; by_cases hn : n ≤ M <;> simp [hn, hF_eq]

/-- Augmentation projection `(id ⊗ ordAug)` collapsing `TensorChain` to `BarChain`. -/
def tensorRightAug (p : ℕ) (G V : Type*) (n : ℕ) :
    TensorChain p G (OrdTuple V) n →ₗ[ZMod p] BarChain p G n :=
  Finsupp.linearCombination (ZMod p) fun ⟨a, (t, _)⟩ =>
    if ha : a.val = n then Finsupp.single (ha ▸ t) (1 : ZMod p) else 0

lemma tensorRightAug_tensorSingleAt_zero (p : ℕ) (G V : Type*) (n : ℕ)
    (t : BarTuple G n) (s : OrdTuple V 0) :
    tensorRightAug p G V n (tensorSingleAt p G (add_zero n) t s) = Finsupp.single t 1 := by
  simp [tensorRightAug, tensorSingleAt]

lemma tensorRightAug_tensorSingleAt_succ (p : ℕ) (G V : Type*) {a b n : ℕ}
    (h : a + (b + 1) = n) (t : BarTuple G a) (s : OrdTuple V (b + 1)) :
    tensorRightAug p G V n (tensorSingleAt p G h t s) = 0 := by
  have hne : a ≠ n := by omega
  simp [tensorRightAug, tensorSingleAt, hne]

lemma tensorRightAug_equiv (p : ℕ) (G V : Type*) [Add G] (n : ℕ) (g : G) :
    (tensorRightAug p G V n).comp (tensorActionLeft p G n g) =
      (barAction p n g).comp (tensorRightAug p G V n) := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, tensorActionLeft_single,
    tensorRightAug, Finsupp.linearCombination_single, one_smul]
  by_cases han : a = n
  · subst han; simp [barAction]
  · simp [han]

lemma tensorRightAug_comp_tensorDiff (p : ℕ) (G V : Type*) (n : ℕ) :
    (tensorRightAug p G V n).comp (tensorDiff p G (ordDiff p V) n) =
      (barDiff p G n).comp (tensorRightAug p G V (n + 1)) := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) : TensorChain p G (OrdTuple V) (n + 1)) =
      tensorProdAt p G (by omega : a + (n + 1 - a) = n + 1)
        (Finsupp.single t 1) (Finsupp.single s 1) := by
    simp [tensorProdAt_single, tensorSingleAt]
  rw [heq]
  have hkill_bar : ∀ {a1 b1 : ℕ} (h1 : a1 + (b1 + 1) = n) (t1 : BarTuple G (a1 + 1)) (s1 : OrdTuple V (b1 + 1)),
      tensorRightAug p G V n (tensorProdAt p G h1 (barDiff p G a1 (Finsupp.single t1 1)) (Finsupp.single s1 1)) = 0 := by
    intro a1 b1 h1 t1 s1
    rw [barDiff, simpDiff_single, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_smul, tensorProdAt_single, tensorRightAug_tensorSingleAt_succ, smul_zero]
  have hkill_ord : ∀ {a1 b1 : ℕ} (h1 : a1 + (b1 + 1) = n) (t1 : BarTuple G a1) (s1 : OrdTuple V (b1 + 2)),
      tensorRightAug p G V n (tensorProdAt p G h1 (Finsupp.single t1 1) (ordDiff p V (b1 + 1) (Finsupp.single s1 1))) = 0 := by
    intro a1 b1 h1 t1 s1
    rw [ordDiff, simpDiff_single, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, map_smul, tensorProdAt_single, tensorRightAug_tensorSingleAt_succ, smul_zero]
  have hmain : ∀ (b : ℕ) (hab : a + b = n + 1) (s' : OrdTuple V b),
      tensorRightAug p G V n (tensorDiff p G (ordDiff p V) n
        (tensorProdAt p G hab (Finsupp.single t 1) (Finsupp.single s' 1))) =
      barDiff p G n (tensorRightAug p G V (n + 1)
        (tensorProdAt p G hab (Finsupp.single t 1) (Finsupp.single s' 1))) := by
    intro b hab s'
    cases b with
    | zero =>
      have han : a = n + 1 := by omega
      subst han
      rw [tensorProdAt_single, tensorRightAug_tensorSingleAt_zero, ← tensorProdAt_single,
        tensorDiff_tensorProdAt_succ_zero, barDiff, simpDiff_single, map_sum,
        LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, map_smul, tensorProdAt_single, tensorRightAug_tensorSingleAt_zero]
    | succ b1 =>
      rw [tensorProdAt_single, tensorRightAug_tensorSingleAt_succ, map_zero, ← tensorProdAt_single]
      cases b1 with
      | zero =>
        have han : a = n := by omega
        subst a
        cases n with
        | zero =>
          rw [tensorDiff_tensorProdAt_zero_succ, ordDiff, simpDiff_single, map_sum, map_sum]
          simp [tensorProdAt_single, tensorRightAug_tensorSingleAt_zero, Fin.sum_univ_two]
        | succ n' =>
          rw [tensorDiff_tensorProdAt_succ_succ, map_add, map_smul, hkill_bar, zero_add]
          rw [ordDiff, simpDiff_single, map_sum, map_sum]
          simp [tensorProdAt_single, tensorRightAug_tensorSingleAt_zero, Fin.sum_univ_two]
      | succ b2 =>
        cases a with
        | zero => rw [tensorDiff_tensorProdAt_zero_succ]; exact hkill_ord _ t s'
        | succ a1 =>
          rw [tensorDiff_tensorProdAt_succ_succ, map_add, map_smul, hkill_bar, hkill_ord, smul_zero, add_zero]
  exact hmain (n + 1 - a) (by omega) s

/-- 2. Equivariant null-homotopy on `C_*^{ord}(L)` through ALL degrees `n <= M` (valid even when `s = 0`). -/
theorem exists_equiv_null_homotopy_ord {p : ℕ} {G V W : Type*}
    [AddCommGroup G] [AddAction G W]
    (K : SimpComplex V) (L : SimpComplex W) (M : ℕ)
    (hLinv : L.IsInvariant (G := G)) (hLvert : ∃ w0 : W, L.IsFace {w0})
    (hLacyc : ∀ i ≤ M, ReducedAcyclic p L i)
    (Ψ : ∀ n, TensorChain p G (OrdTuple V) n →ₗ[ZMod p] OrdChain p W n)
    (hΨ_eq : ∀ n g, (Ψ n).comp (tensorActionLeft p G n g) = (ordAction p n g).comp (Ψ n))
    (hΨ_in : ∀ n ≤ M, ∀ b : TensorBasis G (OrdTuple V) n, OrdTupleIn K b.2.2 →
      OrdChainIn L (Ψ n (Finsupp.single b 1)))
    (hΨ_aug : ∀ z : TensorChain p G (OrdTuple V) 0, TensorOrdIn K z →
      ordAug p W (Ψ 0 z) = tensorOrdAug p G V z)
    (hΨ_diff : ∀ n, n + 1 ≤ M → ∀ z : TensorChain p G (OrdTuple V) (n + 1), TensorOrdIn K z →
      ordDiff p W n (Ψ (n + 1) z) = Ψ n (tensorDiff p G (ordDiff p V) n z)) :
    ∃ (c : ∀ n, BarChain p G n →ₗ[ZMod p] OrdChain p W n)
      (H : ∀ n, TensorChain p G (OrdTuple V) n →ₗ[ZMod p] OrdChain p W (n + 1)),
      (∀ n g, (c n).comp (barAction p n g) = (ordAction p n g).comp (c n)) ∧
      (∀ n ≤ M, ∀ t : BarTuple G n, OrdChainIn L (c n (Finsupp.single t 1))) ∧
      (∀ x : BarChain p G 0, ordAug p W (c 0 x) = barAug p G x) ∧
      (∀ n, n + 1 ≤ M → (ordDiff p W n).comp (c (n + 1)) = (c n).comp (barDiff p G n)) ∧
      (∀ n g, (H n).comp (tensorActionLeft p G n g) = (ordAction p (n + 1) g).comp (H n)) ∧
      (∀ n ≤ M, ∀ b : TensorBasis G (OrdTuple V) n, OrdTupleIn K b.2.2 →
        OrdChainIn L (H n (Finsupp.single b 1))) ∧
      (∀ z : TensorChain p G (OrdTuple V) 0, TensorOrdIn K z →
        ordDiff p W 0 (H 0 z) = Ψ 0 z - c 0 (tensorRightAug p G V 0 z)) ∧
      (∀ n, n + 1 ≤ M → ∀ z : TensorChain p G (OrdTuple V) (n + 1), TensorOrdIn K z →
        ordDiff p W (n + 1) (H (n + 1) z) + H n (tensorDiff p G (ordDiff p V) n z) =
          Ψ (n + 1) z - c (n + 1) (tensorRightAug p G V (n + 1) z)) := by
  have hc_rec : ∀ m ≤ M,
      ∃ c : ∀ n ≤ m, BarChain p G n →ₗ[ZMod p] OrdChain p W n,
        (∀ n (hn : n ≤ m) g, (c n hn).comp (barAction p n g) = (ordAction p n g).comp (c n hn)) ∧
        (∀ n (hn : n ≤ m) (t : BarTuple G n), OrdChainIn L (c n hn (Finsupp.single t 1))) ∧
        (∀ x : BarChain p G 0, ordAug p W (c 0 (Nat.zero_le m) x) = barAug p G x) ∧
        (∀ n (hn : n + 1 ≤ m),
          (ordDiff p W n).comp (c (n + 1) hn) = (c n (Nat.le_of_succ_le hn)).comp (barDiff p G n)) := by
    intro m hm
    induction m with
    | zero =>
      obtain ⟨w0, hw0⟩ := hLvert
      let c0 := barEquivExtend (ordAction p (G := G) (V := W) 0)
        (fun _ : BarTuple G 0 => (Finsupp.single (fun _ => w0) (1 : ZMod p) : OrdChain p W 0))
      refine ⟨fun n hn => (show n = 0 by omega) ▸ c0, ?_, ?_, ?_, fun _ hn => by omega⟩
      · intro n hn g
        have h0 : n = 0 := by omega
        subst h0
        exact barEquivExtend_equiv _ (ordAction_add p 0) _ g
      · intro n hn t
        have h0 : n = 0 := by omega
        subst h0
        rw [barEquivExtend_single]; apply ordChainIn_ordAction hLinv; apply ordChainIn_single _ 1
        have himg : (Finset.univ.image (fun _ : Fin 1 => w0)) = {w0} := by ext x; simp
        simpa [OrdTupleIn, himg] using hw0
      · intro x
        induction x using Finsupp.induction_linear with
        | zero => simp
        | add x1 x2 ih1 ih2 => simp [map_add, ih1, ih2]
        | single t a =>
          rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul]; congr 1
          change ordAug p W (c0 (Finsupp.single t 1)) = barAug p G (Finsupp.single t 1)
          rw [barEquivExtend_single]
          have ha := congrFun (congrArg DFunLike.coe (ordAug_comp_ordAction p (V := W) (t 0)))
            (Finsupp.single (fun _ => w0) (1 : ZMod p))
          simp only [LinearMap.comp_apply] at ha
          rw [ha]; simp [ordAug, barAug, simpAug_single]
    | succ m ih =>
      obtain ⟨c, hc_eq, hc_in, hc_aug, hc_diff⟩ := ih (Nat.le_of_succ_le hm)
      have hstep : ∀ t : BarTuple G (m + 1),
          ∃ b : OrdChain p W (m + 1),
            OrdChainIn L b ∧ ordDiff p W m b = c m le_rfl (barDiff p G m (Finsupp.single t 1)) := by
        intro t
        let y := c m le_rfl (barDiff p G m (Finsupp.single t 1))
        have hy_in : OrdChainIn L y := by
          rw [show y = c m le_rfl (barDiff p G m (Finsupp.single t 1)) from rfl,
            barDiff, simpDiff_single, map_sum]
          exact ordChainIn_sum Finset.univ _ fun i _ => by rw [map_smul]; exact ordChainIn_smul _ (hc_in m le_rfl _)
        cases m with
        | zero =>
          refine hLacyc 0 (Nat.zero_le M) y hy_in ?_
          rw [hc_aug]; simpa using congrFun (congrArg DFunLike.coe (barAug_comp_barDiff p G)) (Finsupp.single t 1)
        | succ m' =>
          refine hLacyc (m' + 1) (Nat.le_of_succ_le hm) y hy_in ?_
          have hcd := congrFun (congrArg DFunLike.coe (hc_diff m' le_rfl)) (barDiff p G (m' + 1) (Finsupp.single t 1))
          simp only [LinearMap.comp_apply] at hcd
          change ordDiff p W m' (c (m' + 1) le_rfl (barDiff p G (m' + 1) (Finsupp.single t 1))) = 0
          rw [hcd]
          have h0 := congrFun (congrArg DFunLike.coe (barDiff_comp p G m')) (Finsupp.single t 1)
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0; rw [h0, map_zero]
      let cm1 := barEquivExtend (ordAction p (G := G) (V := W) (m + 1)) (fun t => Classical.choose (hstep t))
      let c' : ∀ n ≤ m + 1, BarChain p G n →ₗ[ZMod p] OrdChain p W n :=
        fun n hn => if hnm : n ≤ m then c n hnm else (show n = m + 1 by omega) ▸ cm1
      refine ⟨c', ?_, ?_, fun x => by simp only [c', dif_pos (Nat.zero_le m)]; exact hc_aug x, ?_⟩
      · intro n hn g
        by_cases hnm : n ≤ m
        · simp only [c', dif_pos hnm]; exact hc_eq n hnm g
        · have heq : n = m + 1 := by omega
          subst heq
          simp only [c', dif_neg (by omega : ¬ m + 1 ≤ m)]
          exact barEquivExtend_equiv _ (ordAction_add p (m + 1)) _ g
      · intro n hn t
        by_cases hnm : n ≤ m
        · simp only [c', dif_pos hnm]; exact hc_in n hnm t
        · have heq : n = m + 1 := by omega
          subst heq
          simp only [c', dif_neg (by omega : ¬ m + 1 ≤ m)]
          rw [barEquivExtend_single]; exact ordChainIn_ordAction hLinv _ (Classical.choose_spec (hstep _)).1
      · intro n hn
        by_cases hnm : n + 1 ≤ m
        · simp only [c', dif_pos hnm, dif_pos (Nat.le_of_succ_le hnm)]; exact hc_diff n hnm
        · have heq : n = m := by omega
          subst n
          simp only [c', dif_neg (by omega : ¬ m + 1 ≤ m), dif_pos le_rfl]
          apply Finsupp.lhom_ext'; intro t; apply LinearMap.ext_ring
          simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
          let t0 := barTupleShift (-t 0) t
          have ht : Finsupp.single t (1 : ZMod p) = barAction p (m + 1) (t 0) (Finsupp.single t0 1) := by
            simp [barAction, t0, barTupleShift_recover]
          rw [ht]
          have hL1 := congrFun (congrArg DFunLike.coe
            (barEquivExtend_equiv _ (ordAction_add p (m + 1)) (fun s => Classical.choose (hstep s)) (t 0))) (Finsupp.single t0 1)
          have hL2 := congrFun (congrArg DFunLike.coe (ordAction_comp_ordDiff p (V := W) m (t 0))) (cm1 (Finsupp.single t0 1))
          have hR1 := congrFun (congrArg DFunLike.coe (barAction_comp_barDiff p m (t 0))) (Finsupp.single t0 1)
          have hR2 := congrFun (congrArg DFunLike.coe (hc_eq m le_rfl (t 0))) (barDiff p G m (Finsupp.single t0 1))
          simp only [LinearMap.comp_apply] at hL1 hL2 hR1 hR2
          change ordDiff p W m (cm1 (barAction p (m + 1) (t 0) (Finsupp.single t0 1))) = _
          rw [hL1, ← hL2, ← hR1, hR2]; congr 1
          rw [barEquivExtend_single_zero _ (ordAction_zero p (m + 1)) _ t0 (barTupleShift_canon_zero t)]
          exact (Classical.choose_spec (hstep t0)).2
  obtain ⟨c0, hc0_eq, hc0_in, hc0_aug, hc0_diff⟩ := hc_rec M le_rfl
  let c : ∀ n, BarChain p G n →ₗ[ZMod p] OrdChain p W n := fun n => if hn : n ≤ M then c0 n hn else 0
  have hc_eq : ∀ n g, (c n).comp (barAction p n g) = (ordAction p n g).comp (c n) := by
    intro n g; by_cases hn : n ≤ M <;> simp [c, hn, hc0_eq]
  have hc_in : ∀ n ≤ M, ∀ t : BarTuple G n, OrdChainIn L (c n (Finsupp.single t 1)) := by
    intro n hn t; simp only [c, dif_pos hn]; exact hc0_in n hn t
  have hc_aug : ∀ x : BarChain p G 0, ordAug p W (c 0 x) = barAug p G x := by
    intro x; simp only [c, dif_pos (Nat.zero_le M)]; exact hc0_aug x
  have hc_diff : ∀ n, n + 1 ≤ M → (ordDiff p W n).comp (c (n + 1)) = (c n).comp (barDiff p G n) := by
    intro n hn; simp only [c, dif_pos hn, dif_pos (Nat.le_of_succ_le hn)]; exact hc0_diff n hn
  let cProj : ∀ n, TensorChain p G (OrdTuple V) n →ₗ[ZMod p] OrdChain p W n :=
    fun n => (c n).comp (tensorRightAug p G V n)
  have hcProj_in : ∀ n ≤ M, ∀ b : TensorBasis G (OrdTuple V) n, OrdChainIn L (cProj n (Finsupp.single b 1)) := by
    intro n hn ⟨⟨a, ha⟩, ⟨t, s⟩⟩
    simp only [cProj, LinearMap.comp_apply, tensorRightAug, Finsupp.linearCombination_single, one_smul]
    by_cases han : a = n
    · subst han; simp only [dif_pos rfl]; exact hc_in a hn t
    · simp [han, ordChainIn_zero]
  have hcProj_eq : ∀ n g, (cProj n).comp (tensorActionLeft p G n g) = (ordAction p n g).comp (cProj n) := by
    intro n g; rw [LinearMap.comp_assoc, tensorRightAug_equiv, ← LinearMap.comp_assoc, hc_eq, LinearMap.comp_assoc]
  have hcProj_diff : ∀ n, n + 1 ≤ M →
      (ordDiff p W n).comp (cProj (n + 1)) = (cProj n).comp (tensorDiff p G (ordDiff p V) n) := by
    intro n hn
    change ((ordDiff p W n).comp (c (n + 1))).comp (tensorRightAug p G V (n + 1)) =
      (c n).comp ((tensorRightAug p G V n).comp (tensorDiff p G (ordDiff p V) n))
    rw [hc_diff n hn, tensorRightAug_comp_tensorDiff, LinearMap.comp_assoc]
  have hH_rec : ∀ m ≤ M,
      ∃ H : ∀ n ≤ m, TensorChain p G (OrdTuple V) n →ₗ[ZMod p] OrdChain p W (n + 1),
        (∀ n (hn : n ≤ m) g, (H n hn).comp (tensorActionLeft p G n g) =
          (ordAction p (n + 1) g).comp (H n hn)) ∧
        (∀ n (hn : n ≤ m) (b : TensorBasis G (OrdTuple V) n), OrdTupleIn K b.2.2 →
          OrdChainIn L (H n hn (Finsupp.single b 1))) ∧
        (∀ z : TensorChain p G (OrdTuple V) 0, TensorOrdIn K z →
          ordDiff p W 0 (H 0 (Nat.zero_le m) z) = Ψ 0 z - cProj 0 z) ∧
        (∀ n (hn : n + 1 ≤ m) (z : TensorChain p G (OrdTuple V) (n + 1)), TensorOrdIn K z →
          ordDiff p W (n + 1) (H (n + 1) hn z) +
            H n (Nat.le_of_succ_le hn) (tensorDiff p G (ordDiff p V) n z) =
          Ψ (n + 1) z - cProj (n + 1) z) := by
    intro m hm
    induction m with
    | zero =>
      have hstep0 : ∀ b : TensorBasis G (OrdTuple V) 0, OrdTupleIn K b.2.2 →
          ∃ u : OrdChain p W 1,
            OrdChainIn L u ∧ ordDiff p W 0 u = Ψ 0 (Finsupp.single b 1) - cProj 0 (Finsupp.single b 1) := by
        intro b hb
        refine hLacyc 0 (Nat.zero_le M) _
          (ordChainIn_sub (hΨ_in 0 (Nat.zero_le M) b hb) (hcProj_in 0 (Nat.zero_le M) b)) ?_
        rw [map_sub, hΨ_aug _ (tensorOrdIn_single hb 1)]
        rcases b with ⟨⟨a, ha⟩, ⟨t, s⟩⟩
        have ha0 : a = 0 := by omega
        subst ha0
        change tensorOrdAug p G V (Finsupp.single ⟨⟨0, ha⟩, (t, s)⟩ 1) -
          ordAug p W (c 0 (tensorRightAug p G V 0 (Finsupp.single ⟨⟨0, ha⟩, (t, s)⟩ 1))) = 0
        rw [hc_aug]; simp [tensorOrdAug, tensorRightAug, barAug, simpAug_single]
      let f0 : TensorBasis G (OrdTuple V) 0 → OrdChain p W 1 := fun b =>
        if hb : OrdTupleIn K b.2.2 then Classical.choose (hstep0 b hb) else 0
      let H0 := equivExtend (ordAction p (G := G) (V := W) 1) f0
      refine ⟨fun n hn => (show n = 0 by omega) ▸ H0, ?_, ?_, ?_, fun _ hn => by omega⟩
      · intro n hn g
        have h0 : n = 0 := by omega
        subst h0
        exact equivExtend_equiv _ (ordAction_add p 1) f0 g
      · intro n hn b hb
        have h0 : n = 0 := by omega
        subst h0
        rw [equivExtend_single]; apply ordChainIn_ordAction hLinv
        simp only [f0, dif_pos hb]
        exact (Classical.choose_spec (hstep0 ⟨b.1, (barTupleShift (-b.2.1 0) b.2.1, b.2.2)⟩ hb)).1
      · intro z hz
        refine tensor_equiv_eq_on_in (ordAction p 0) ((ordDiff p W 0).comp H0) (Ψ 0 - cProj 0) ?_ ?_ ?_ hz
        · intro g
          rw [LinearMap.comp_assoc, equivExtend_equiv _ (ordAction_add p 1) f0 g,
            ← LinearMap.comp_assoc, ← ordAction_comp_ordDiff, LinearMap.comp_assoc]
        · intro g; apply LinearMap.ext; intro x
          have e1 := congrFun (congrArg DFunLike.coe (hΨ_eq 0 g)) x
          have e2 := congrFun (congrArg DFunLike.coe (hcProj_eq 0 g)) x
          simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub] at e1 e2 ⊢; rw [e1, e2]
        · intro b hb0 hbK
          simp only [LinearMap.comp_apply, LinearMap.sub_apply]
          rw [equivExtend_single_zero _ (ordAction_zero p 1) f0 b hb0]
          simp only [f0, dif_pos hbK]; exact (Classical.choose_spec (hstep0 b hbK)).2
    | succ m ih =>
      obtain ⟨H, hH_eq, hH_in, hH_zero, hH_succ⟩ := ih (Nat.le_of_succ_le hm)
      have hstep : ∀ b : TensorBasis G (OrdTuple V) (m + 1), OrdTupleIn K b.2.2 →
          ∃ u : OrdChain p W (m + 2),
            OrdChainIn L u ∧
            ordDiff p W (m + 1) u =
              Ψ (m + 1) (Finsupp.single b 1) - cProj (m + 1) (Finsupp.single b 1) -
                H m le_rfl (tensorDiff p G (ordDiff p V) m (Finsupp.single b 1)) := by
        intro b hb
        let d := tensorDiff p G (ordDiff p V) m (Finsupp.single b 1)
        have hd_in : TensorOrdIn K d := tensorOrdIn_tensorDiff (tensorOrdIn_single hb 1)
        have hHd_in : OrdChainIn L (H m le_rfl d) := by
          rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
          refine ordChainIn_sum d.support _ fun x hx => ?_
          rw [← mul_one (d x), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
          exact ordChainIn_smul _ (hH_in m le_rfl x (hd_in x hx))
        refine hLacyc (m + 1) hm _
          (ordChainIn_sub (ordChainIn_sub (hΨ_in (m + 1) hm b hb) (hcProj_in (m + 1) hm b)) hHd_in) ?_
        simp only [map_sub]
        rw [hΨ_diff m hm _ (tensorOrdIn_single hb 1)]
        have hc1 := congrFun (congrArg DFunLike.coe (hcProj_diff m hm)) (Finsupp.single b 1)
        simp only [LinearMap.comp_apply] at hc1; rw [hc1]
        cases m with
        | zero => rw [hH_zero d hd_in]; abel
        | succ m' =>
          have hs := hH_succ m' le_rfl d hd_in
          have hdd : tensorDiff p G (ordDiff p V) m' d = 0 := by
            simpa [d] using congrFun (congrArg DFunLike.coe
              (tensorDiff_comp p G (ordDiff p V) (ordDiff_comp p V) m')) (Finsupp.single b 1)
          rw [hdd, map_zero, add_zero] at hs; rw [hs]; abel
      let f0 : TensorBasis G (OrdTuple V) (m + 1) → OrdChain p W (m + 2) := fun b =>
        if hb : OrdTupleIn K b.2.2 then Classical.choose (hstep b hb) else 0
      let Hm1 := equivExtend (ordAction p (G := G) (V := W) (m + 2)) f0
      let H' : ∀ n ≤ m + 1, TensorChain p G (OrdTuple V) n →ₗ[ZMod p] OrdChain p W (n + 1) :=
        fun n hn => if hnm : n ≤ m then H n hnm else (show n = m + 1 by omega) ▸ Hm1
      refine ⟨H', ?_, ?_, fun z hz => by simp only [H', dif_pos (Nat.zero_le m)]; exact hH_zero z hz, ?_⟩
      · intro n hn g
        by_cases hnm : n ≤ m
        · simp only [H', dif_pos hnm]; exact hH_eq n hnm g
        · have heq : n = m + 1 := by omega
          subst heq
          simp only [H', dif_neg (by omega : ¬ m + 1 ≤ m)]
          exact equivExtend_equiv _ (ordAction_add p (m + 2)) f0 g
      · intro n hn b hb
        by_cases hnm : n ≤ m
        · simp only [H', dif_pos hnm]; exact hH_in n hnm b hb
        · have heq : n = m + 1 := by omega
          subst heq
          simp only [H', dif_neg (by omega : ¬ m + 1 ≤ m)]
          rw [equivExtend_single]; apply ordChainIn_ordAction hLinv
          simp only [f0, dif_pos hb]
          exact (Classical.choose_spec (hstep ⟨b.1, (barTupleShift (-b.2.1 0) b.2.1, b.2.2)⟩ hb)).1
      · intro n hn z hz
        by_cases hnm : n + 1 ≤ m
        · simp only [H', dif_pos hnm, dif_pos (Nat.le_of_succ_le hnm)]; exact hH_succ n hnm z hz
        · have heq : n = m := by omega
          subst n
          simp only [H', dif_neg (by omega : ¬ m + 1 ≤ m), dif_pos le_rfl]
          refine tensor_equiv_eq_on_in (ordAction p (m + 1))
            ((ordDiff p W (m + 1)).comp Hm1 + (H m le_rfl).comp (tensorDiff p G (ordDiff p V) m))
            (Ψ (m + 1) - cProj (m + 1)) ?_ ?_ ?_ hz
          · intro g; apply LinearMap.ext; intro x
            have e1 := congrFun (congrArg DFunLike.coe (equivExtend_equiv _ (ordAction_add p (m + 2)) f0 g)) x
            have e2 := congrFun (congrArg DFunLike.coe (ordAction_comp_ordDiff p (V := W) (m + 1) g)) (Hm1 x)
            have e3 := congrFun (congrArg DFunLike.coe (tensorActionLeft_comp_tensorDiff p G (ordDiff p V) m g)) x
            have e4 := congrFun (congrArg DFunLike.coe (hH_eq m le_rfl g)) (tensorDiff p G (ordDiff p V) m x)
            simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at e1 e2 e3 e4 ⊢
            rw [e1, ← e2, ← e3, e4]
          · intro g; apply LinearMap.ext; intro x
            have e1 := congrFun (congrArg DFunLike.coe (hΨ_eq (m + 1) g)) x
            have e2 := congrFun (congrArg DFunLike.coe (hcProj_eq (m + 1) g)) x
            simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub] at e1 e2 ⊢; rw [e1, e2]
          · intro b hb0 hbK
            simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply]
            rw [equivExtend_single_zero _ (ordAction_zero p (m + 2)) f0 b hb0]
            simp only [f0, dif_pos hbK]; rw [(Classical.choose_spec (hstep b hbK)).2]; abel
  obtain ⟨H0, hH0_eq, hH0_in, hH0_zero, hH0_succ⟩ := hH_rec M le_rfl
  refine ⟨c, fun n => if hn : n ≤ M then H0 n hn else 0,
    hc_eq, hc_in, hc_aug, hc_diff, ?_,
    fun n hn b hb => by simp only [dif_pos hn]; exact hH0_in n hn b hb,
    fun z hz => by simp only [dif_pos (Nat.zero_le M)]; exact hH0_zero z hz,
    fun n hn z hz => by simp only [dif_pos hn, dif_pos (Nat.le_of_succ_le hn)]; exact hH0_succ n hn z hz⟩
  intro n g; by_cases hn : n ≤ M <;> simp [hn, hH0_eq]

/-! ### Section 2: `SingContractible`, spherical-cap union cone, and cap-cone homotopy -/

/-- Chain-level contractibility structure for a subset `S ⊆ X` in singular chains. -/
structure SingContractible (p : ℕ) {X : Type*} [TopologicalSpace X] (S : Set X) where
  pt : X
  pt_mem : pt ∈ S
  cone : ∀ k, SingChain p X k →ₗ[ZMod p] SingChain p X (k + 1)
  cone_in : ∀ k c, SingChainIn S c → SingChainIn S (cone k c)
  diff_cone_zero : ∀ c, SingChainIn S c → singDiff p X 0 (cone 0 c) =
    c - (singAug p X c) • Finsupp.single (ContinuousMap.const _ pt) (1 : ZMod p)
  diff_cone_succ : ∀ k c, SingChainIn S c → singDiff p X (k + 1) (cone (k + 1) c) =
    c - cone k (singDiff p X k c)

/-- 3. Equivariant cap-cone homotopy on `SingChain p X` through ALL degrees `n <= M`. -/
theorem exists_equiv_cap_homotopy_sing {p : ℕ} {G V X : Type*}
    [TopologicalSpace X] [AddCommGroup G] [AddAction G X] [ContinuousConstVAdd G X]
    (K : SimpComplex V) (D : Finset V → Set X) (M : ℕ)
    (hmono : ∀ {F1 F2}, F1 ⊆ F2 → D F1 ⊆ D F2)
    (hDinv : ∀ F, K.IsFace F → ∀ (g : G) x, x ∈ D F → g +ᵥ x ∈ D F)
    (hDcon : ∀ F, K.IsFace F → SingContractible p (D F))
    (F1 F2 : ∀ n, TensorChain p G (OrdTuple V) n →ₗ[ZMod p] SingChain p X n)
    (h1_eq : ∀ n g, (F1 n).comp (tensorActionLeft p G n g) = (singAction p n g).comp (F1 n))
    (h2_eq : ∀ n g, (F2 n).comp (tensorActionLeft p G n g) = (singAction p n g).comp (F2 n))
    (h1_in : ∀ n ≤ M, ∀ b : TensorBasis G (OrdTuple V) n, OrdTupleIn K b.2.2 →
      SingChainIn (D (tupleVerts b.2.2)) (F1 n (Finsupp.single b 1)))
    (h2_in : ∀ n ≤ M, ∀ b : TensorBasis G (OrdTuple V) n, OrdTupleIn K b.2.2 →
      SingChainIn (D (tupleVerts b.2.2)) (F2 n (Finsupp.single b 1)))
    (haug : ∀ z : TensorChain p G (OrdTuple V) 0, TensorOrdIn K z →
      singAug p X (F1 0 z) = singAug p X (F2 0 z))
    (h1_diff : ∀ n, n + 1 ≤ M → ∀ z : TensorChain p G (OrdTuple V) (n + 1), TensorOrdIn K z →
      singDiff p X n (F1 (n + 1) z) = F1 n (tensorDiff p G (ordDiff p V) n z))
    (h2_diff : ∀ n, n + 1 ≤ M → ∀ z : TensorChain p G (OrdTuple V) (n + 1), TensorOrdIn K z →
      singDiff p X n (F2 (n + 1) z) = F2 n (tensorDiff p G (ordDiff p V) n z)) :
    ∃ H : ∀ n, TensorChain p G (OrdTuple V) n →ₗ[ZMod p] SingChain p X (n + 1),
      (∀ n g, (H n).comp (tensorActionLeft p G n g) = (singAction p (n + 1) g).comp (H n)) ∧
      (∀ n ≤ M, ∀ b : TensorBasis G (OrdTuple V) n, OrdTupleIn K b.2.2 →
        SingChainIn (D (tupleVerts b.2.2)) (H n (Finsupp.single b 1))) ∧
      (∀ z : TensorChain p G (OrdTuple V) 0, TensorOrdIn K z →
        singDiff p X 0 (H 0 z) = F1 0 z - F2 0 z) ∧
      (∀ n, n + 1 ≤ M → ∀ z : TensorChain p G (OrdTuple V) (n + 1), TensorOrdIn K z →
        singDiff p X (n + 1) (H (n + 1) z) + H n (tensorDiff p G (ordDiff p V) n z) =
          F1 (n + 1) z - F2 (n + 1) z) := by
  have hrec : ∀ m ≤ M,
      ∃ H : ∀ n ≤ m, TensorChain p G (OrdTuple V) n →ₗ[ZMod p] SingChain p X (n + 1),
        (∀ n (hn : n ≤ m) g, (H n hn).comp (tensorActionLeft p G n g) =
          (singAction p (n + 1) g).comp (H n hn)) ∧
        (∀ n (hn : n ≤ m) (b : TensorBasis G (OrdTuple V) n), OrdTupleIn K b.2.2 →
          SingChainIn (D (tupleVerts b.2.2)) (H n hn (Finsupp.single b 1))) ∧
        (∀ z : TensorChain p G (OrdTuple V) 0, TensorOrdIn K z →
          singDiff p X 0 (H 0 (Nat.zero_le m) z) = F1 0 z - F2 0 z) ∧
        (∀ n (hn : n + 1 ≤ m) (z : TensorChain p G (OrdTuple V) (n + 1)), TensorOrdIn K z →
          singDiff p X (n + 1) (H (n + 1) hn z) +
            H n (Nat.le_of_succ_le hn) (tensorDiff p G (ordDiff p V) n z) =
          F1 (n + 1) z - F2 (n + 1) z) := by
    intro m hm
    induction m with
    | zero =>
      let f0 : TensorBasis G (OrdTuple V) 0 → SingChain p X 1 := fun b =>
        if hb : OrdTupleIn K b.2.2 then
          (hDcon _ hb).cone 0 (F1 0 (Finsupp.single b 1) - F2 0 (Finsupp.single b 1))
        else 0
      let H0 := equivExtend (singAction p (G := G) (X := X) 1) f0
      refine ⟨fun n hn => (show n = 0 by omega) ▸ H0, ?_, ?_, ?_, fun _ hn => by omega⟩
      · intro n hn g
        have h0 : n = 0 := by omega
        subst h0
        exact equivExtend_equiv _ (singAction_add p 1) f0 g
      · intro n hn b hb
        have h0 : n = 0 := by omega
        subst h0
        rw [equivExtend_single]; apply singChainIn_singAction (hDinv _ hb)
        simp only [f0, dif_pos hb]
        exact (hDcon _ hb).cone_in 0 _
          (singChainIn_sub (h1_in 0 (Nat.zero_le M) _ hb) (h2_in 0 (Nat.zero_le M) _ hb))
      · intro z hz
        refine tensor_equiv_eq_on_in (singAction p 0) ((singDiff p X 0).comp H0) (F1 0 - F2 0) ?_ ?_ ?_ hz
        · intro g
          rw [LinearMap.comp_assoc, equivExtend_equiv _ (singAction_add p 1) f0 g,
            ← LinearMap.comp_assoc, ← singAction_comp_singDiff, LinearMap.comp_assoc]
        · intro g; apply LinearMap.ext; intro x
          have e1 := congrFun (congrArg DFunLike.coe (h1_eq 0 g)) x
          have e2 := congrFun (congrArg DFunLike.coe (h2_eq 0 g)) x
          simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub] at e1 e2 ⊢; rw [e1, e2]
        · intro b hb0 hbK
          simp only [LinearMap.comp_apply, LinearMap.sub_apply]
          rw [equivExtend_single_zero _ (singAction_zero p 1) f0 b hb0]
          simp only [f0, dif_pos hbK]
          rw [(hDcon _ hbK).diff_cone_zero _
            (singChainIn_sub (h1_in 0 (Nat.zero_le M) b hbK) (h2_in 0 (Nat.zero_le M) b hbK)),
            map_sub, haug _ (tensorOrdIn_single hbK 1), sub_self, zero_smul, sub_zero]
    | succ m ih =>
      obtain ⟨H, hH_eq, hH_in, hH_zero, hH_succ⟩ := ih (Nat.le_of_succ_le hm)
      let f0 : TensorBasis G (OrdTuple V) (m + 1) → SingChain p X (m + 2) := fun b =>
        if hb : OrdTupleIn K b.2.2 then
          (hDcon _ hb).cone (m + 1)
            (F1 (m + 1) (Finsupp.single b 1) - F2 (m + 1) (Finsupp.single b 1) -
              H m le_rfl (tensorDiff p G (ordDiff p V) m (Finsupp.single b 1)))
        else 0
      let Hm1 := equivExtend (singAction p (G := G) (X := X) (m + 2)) f0
      let H' : ∀ n ≤ m + 1, TensorChain p G (OrdTuple V) n →ₗ[ZMod p] SingChain p X (n + 1) :=
        fun n hn => if hnm : n ≤ m then H n hnm else (show n = m + 1 by omega) ▸ Hm1
      refine ⟨H', ?_, ?_, fun z hz => by simp only [H', dif_pos (Nat.zero_le m)]; exact hH_zero z hz, ?_⟩
      · intro n hn g
        by_cases hnm : n ≤ m
        · simp only [H', dif_pos hnm]; exact hH_eq n hnm g
        · have heq : n = m + 1 := by omega
          subst heq
          simp only [H', dif_neg (by omega : ¬ m + 1 ≤ m)]
          exact equivExtend_equiv _ (singAction_add p (m + 2)) f0 g
      · intro n hn b hb
        by_cases hnm : n ≤ m
        · simp only [H', dif_pos hnm]; exact hH_in n hnm b hb
        · have heq : n = m + 1 := by omega
          subst heq
          simp only [H', dif_neg (by omega : ¬ m + 1 ≤ m)]
          rw [equivExtend_single]; apply singChainIn_singAction (hDinv _ hb)
          simp only [f0, dif_pos hb]
          exact (hDcon _ hb).cone_in (m + 1) _
            (singChainIn_sub
              (singChainIn_sub (h1_in (m + 1) hm _ hb) (h2_in (m + 1) hm _ hb))
              (carried_sing_apply_tensorDiff hmono (H m le_rfl) (hH_in m le_rfl) _ hb))
      · intro n hn z hz
        by_cases hnm : n + 1 ≤ m
        · simp only [H', dif_pos hnm, dif_pos (Nat.le_of_succ_le hnm)]; exact hH_succ n hnm z hz
        · have heq : n = m := by omega
          subst n
          simp only [H', dif_neg (by omega : ¬ m + 1 ≤ m), dif_pos le_rfl]
          refine tensor_equiv_eq_on_in (singAction p (m + 1))
            ((singDiff p X (m + 1)).comp Hm1 + (H m le_rfl).comp (tensorDiff p G (ordDiff p V) m))
            (F1 (m + 1) - F2 (m + 1)) ?_ ?_ ?_ hz
          · intro g; apply LinearMap.ext; intro x
            have e1 := congrFun (congrArg DFunLike.coe (equivExtend_equiv _ (singAction_add p (m + 2)) f0 g)) x
            have e2 := congrFun (congrArg DFunLike.coe (singAction_comp_singDiff p (X := X) (m + 1) g)) (Hm1 x)
            have e3 := congrFun (congrArg DFunLike.coe (tensorActionLeft_comp_tensorDiff p G (ordDiff p V) m g)) x
            have e4 := congrFun (congrArg DFunLike.coe (hH_eq m le_rfl g)) (tensorDiff p G (ordDiff p V) m x)
            simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at e1 e2 e3 e4 ⊢
            rw [e1, ← e2, ← e3, e4]
          · intro g; apply LinearMap.ext; intro x
            have e1 := congrFun (congrArg DFunLike.coe (h1_eq (m + 1) g)) x
            have e2 := congrFun (congrArg DFunLike.coe (h2_eq (m + 1) g)) x
            simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub] at e1 e2 ⊢; rw [e1, e2]
          · intro b hb0 hbK
            simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply]
            rw [equivExtend_single_zero _ (singAction_zero p (m + 2)) f0 b hb0]
            simp only [f0, dif_pos hbK]
            let d := tensorDiff p G (ordDiff p V) m (Finsupp.single b 1)
            have hy_in := singChainIn_sub
              (singChainIn_sub (h1_in (m + 1) hm b hbK) (h2_in (m + 1) hm b hbK))
              (carried_sing_apply_tensorDiff hmono (H m le_rfl) (hH_in m le_rfl) b hbK)
            rw [(hDcon _ hbK).diff_cone_succ m _ hy_in]
            have hd_in : TensorOrdIn K d := tensorOrdIn_tensorDiff (tensorOrdIn_single hbK 1)
            have hcyc : singDiff p X m
                (F1 (m + 1) (Finsupp.single b 1) - F2 (m + 1) (Finsupp.single b 1) - H m le_rfl d) = 0 := by
              simp only [map_sub]
              rw [h1_diff m hm _ (tensorOrdIn_single hbK 1), h2_diff m hm _ (tensorOrdIn_single hbK 1)]
              cases m with
              | zero => rw [hH_zero d hd_in]; abel
              | succ m' =>
                have hs := hH_succ m' le_rfl d hd_in
                have hdd : tensorDiff p G (ordDiff p V) m' d = 0 := by
                  simpa [d] using congrFun (congrArg DFunLike.coe
                    (tensorDiff_comp p G (ordDiff p V) (ordDiff_comp p V) m')) (Finsupp.single b 1)
                rw [hdd, map_zero, add_zero] at hs; rw [hs]; abel
            rw [hcyc, map_zero, sub_zero]; abel
  obtain ⟨H0, hH0_eq, hH0_in, hH0_zero, hH0_succ⟩ := hrec M le_rfl
  refine ⟨fun n => if hn : n ≤ M then H0 n hn else 0, ?_,
    fun n hn b hb => by simp only [dif_pos hn]; exact hH0_in n hn b hb,
    fun z hz => by simp only [dif_pos (Nat.zero_le M)]; exact hH0_zero z hz,
    fun n hn z hz => by simp only [dif_pos hn, dif_pos (Nat.le_of_succ_le hn)]; exact hH0_succ n hn z hz⟩
  intro n g; by_cases hn : n ≤ M <;> simp [hn, hH0_eq]

/-! ### Explicit monotone spherical-cap union cone `sphericalCapUnion_singContractible` -/

section SphericalCap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit sphere `{y : E // ‖y‖ = 1}`. -/
abbrev UnitSphereE (E : Type*) [NormedAddCommGroup E] := { y : E // ‖y‖ = 1 }

/-- Single spherical cap `{u ∈ S(E) : ⟨y0, u⟩ ≤ 1 / 2}`. -/
def sphericalCap (y0 : UnitSphereE E) : Set (UnitSphereE E) :=
  { u | @inner ℝ E _ y0.val u.val ≤ (1 : ℝ) / 2 }

/-- Monotone union of spherical caps `{u ∈ S(E) : ∃ y ∈ Y, ⟨y, u⟩ ≤ 1 / 2}`. -/
def sphericalCapUnion (Y : Set (UnitSphereE E)) : Set (UnitSphereE E) :=
  { u | ∃ y ∈ Y, @inner ℝ E _ y.val u.val ≤ (1 : ℝ) / 2 }

lemma sphericalCapUnion_mono {Y1 Y2 : Set (UnitSphereE E)} (h12 : Y1 ⊆ Y2) :
    sphericalCapUnion Y1 ⊆ sphericalCapUnion Y2 :=
  fun _ ⟨y, hy, hle⟩ => ⟨y, h12 hy, hle⟩

private lemma cap_inner_le_three_quarters {y0 y u : UnitSphereE E}
    (hd : ‖y.val - y0.val‖ ≤ (1 : ℝ) / 4) (hu : @inner ℝ E _ y.val u.val ≤ (1 : ℝ) / 2) :
    @inner ℝ E _ y0.val u.val ≤ (3 : ℝ) / 4 := by
  have hcs : @inner ℝ E _ (y0.val - y.val) u.val ≤ ‖y0.val - y.val‖ * ‖u.val‖ :=
    real_inner_le_norm _ _
  rw [norm_sub_rev, u.property, mul_one] at hcs
  have hsplit : @inner ℝ E _ y0.val u.val =
      @inner ℝ E _ y.val u.val + @inner ℝ E _ (y0.val - y.val) u.val := by
    rw [inner_sub_left]; ring
  linarith

private lemma cap_combo_norm_ge {y0 u : UnitSphereE E}
    (hu : @inner ℝ E _ y0.val u.val ≤ (3 : ℝ) / 4) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 : ℝ) / 4 ≤ ‖(1 - t) • u.val - t • y0.val‖ := by
  have hsq : ((1 : ℝ) / 4) ^ 2 ≤ ‖(1 - t) • u.val - t • y0.val‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg ht0, u.property, y0.property, mul_one, mul_one,
      inner_smul_left, inner_smul_right, real_inner_comm]
    simp only [conj_trivial]
    have hprod : 0 ≤ (1 - t) * t := mul_nonneg (by linarith) ht0
    have hq : (1 : ℝ) / 16 ≤ (1 - t) ^ 2 - 2 * ((1 - t) * t * (3 / 4)) + t ^ 2 := by
      nlinarith [sq_nonneg (t - 1 / 2)]
    nlinarith
  nlinarith [norm_nonneg ((1 - t) • u.val - t • y0.val)]

private lemma cap_combo_inner_le {y0 y u : UnitSphereE E}
    (hd : ‖y.val - y0.val‖ ≤ (1 : ℝ) / 4) (hu : @inner ℝ E _ y.val u.val ≤ (1 : ℝ) / 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    @inner ℝ E _ y.val (‖(1 - t) • u.val - t • y0.val‖⁻¹ • ((1 - t) • u.val - t • y0.val)) ≤
      (1 : ℝ) / 2 := by
  set v : E := (1 - t) • u.val - t • y0.val
  have hu34 := cap_inner_le_three_quarters hd hu
  have hv_ge : (1 : ℝ) / 4 ≤ ‖v‖ := cap_combo_norm_ge hu34 ht0 ht1
  have hv_pos : 0 < ‖v‖ := by linarith
  have hyy0 : (31 : ℝ) / 32 ≤ @inner ℝ E _ y.val y0.val := by
    have hns : ‖y.val - y0.val‖ ^ 2 = 2 - 2 * @inner ℝ E _ y.val y0.val := by
      rw [norm_sub_sq_real, y.property, y0.property]; ring
    nlinarith [norm_nonneg (y.val - y0.val)]
  rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]
  have hnum : (1 - t) * @inner ℝ E _ y.val u.val - t * @inner ℝ E _ y.val y0.val ≤
      (16 - 47 * t) / 32 := by nlinarith
  by_cases hsign : 16 - 47 * t ≤ 0
  · have hle0 : (1 - t) * @inner ℝ E _ y.val u.val - t * @inner ℝ E _ y.val y0.val ≤ 0 := by linarith
    have hmul := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hv_pos.le) hle0
    linarith
  · push_neg at hsign
    have hv_sq : 1 - (7 : ℝ) / 2 * t + (7 : ℝ) / 2 * t ^ 2 ≤ ‖v‖ ^ 2 := by
      have hsq : ‖v‖ ^ 2 = (1 - t) ^ 2 - 2 * ((1 - t) * t * @inner ℝ E _ y0.val u.val) + t ^ 2 := by
        simp only [v]
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg ht0, u.property, y0.property, mul_one, mul_one,
          inner_smul_left, inner_smul_right, real_inner_comm]
        simp only [conj_trivial]; ring
      have hprod : 0 ≤ (1 - t) * t := mul_nonneg (by linarith) ht0
      nlinarith
    have hbd : (16 - 47 * t) / 32 ≤ ‖v‖ / 2 := by
      have hsq2 : ((16 - 47 * t) / 32) ^ 2 ≤ (‖v‖ / 2) ^ 2 := by nlinarith
      nlinarith [norm_nonneg v]
    rw [inv_mul_le_iff₀ hv_pos]; linarith

private lemma cap_combo_dist_pole {y0 u : UnitSphereE E}
    (hu : @inner ℝ E _ y0.val u.val ≤ (3 : ℝ) / 4) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖‖(1 - t) • u.val - t • y0.val‖⁻¹ • ((1 - t) • u.val - t • y0.val) - (-y0.val)‖ ≤
      16 * (1 - t) := by
  set v : E := (1 - t) • u.val - t • y0.val
  have hv_ge : (1 : ℝ) / 4 ≤ ‖v‖ := cap_combo_norm_ge hu ht0 ht1
  have hv_pos : 0 < ‖v‖ := by linarith
  have hv_diff : ‖v - (-y0.val)‖ ≤ 2 * (1 - t) := by
    have heq : v - (-y0.val) = (1 - t) • (u.val + y0.val) := by simp only [v]; module
    rw [heq, norm_smul, Real.norm_of_nonneg (by linarith)]
    have htri : ‖u.val + y0.val‖ ≤ 2 := by
      calc ‖u.val + y0.val‖ ≤ ‖u.val‖ + ‖y0.val‖ := norm_add_le _ _
        _ = 2 := by rw [u.property, y0.property]; norm_num
    nlinarith
  have hnorm_diff : |1 - ‖v‖| ≤ ‖v - (-y0.val)‖ := by
    have h1 : |‖-y0.val‖ - ‖v‖| ≤ ‖(-y0.val) - v‖ := abs_norm_sub_norm_le _ _
    rw [norm_neg, y0.property, norm_sub_rev (-y0.val) v] at h1; exact h1
  have hrew : ‖v‖⁻¹ • v - (-y0.val) = ‖v‖⁻¹ • ((v - (-y0.val)) + (1 - ‖v‖) • (-y0.val)) := by
    calc ‖v‖⁻¹ • v - (-y0.val)
        = ‖v‖⁻¹ • v - (‖v‖⁻¹ * ‖v‖) • (-y0.val) := by rw [inv_mul_cancel₀ hv_pos.ne', one_smul]
      _ = ‖v‖⁻¹ • v - ‖v‖⁻¹ • (‖v‖ • (-y0.val)) := by rw [mul_smul]
      _ = ‖v‖⁻¹ • (v - ‖v‖ • (-y0.val)) := by rw [← smul_sub]
      _ = ‖v‖⁻¹ • ((v - (-y0.val)) + (1 - ‖v‖) • (-y0.val)) := by congr 1; module
  rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
  have hnum : ‖(v - (-y0.val)) + (1 - ‖v‖) • (-y0.val)‖ ≤ 4 * (1 - t) := by
    calc ‖(v - (-y0.val)) + (1 - ‖v‖) • (-y0.val)‖
        ≤ ‖v - (-y0.val)‖ + ‖(1 - ‖v‖) • (-y0.val)‖ := norm_add_le _ _
      _ = ‖v - (-y0.val)‖ + |1 - ‖v‖| := by
          rw [norm_smul, Real.norm_eq_abs, norm_neg, y0.property, mul_one]
      _ ≤ 2 * ‖v - (-y0.val)‖ := by linarith
      _ ≤ 4 * (1 - t) := by linarith
  calc ‖v‖⁻¹ * ‖(v - (-y0.val)) + (1 - ‖v‖) • (-y0.val)‖
      ≤ ‖v‖⁻¹ * (4 * (1 - t)) := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hv_pos.le)
    _ ≤ 4 * (4 * (1 - t)) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        rw [inv_le_comm₀ hv_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    _ = 16 * (1 - t) := by ring

private def capProjSimplex {k : ℕ} (w : StdSimplex (k + 1)) (hw : w.val 0 < 1) : StdSimplex k :=
  ⟨fun j => w.val j.succ / (1 - w.val 0), by
    have hpos : 0 < 1 - w.val 0 := by linarith
    refine ⟨fun j => div_nonneg (w.property.1 j.succ) hpos.le, ?_⟩
    rw [← Finset.sum_div]
    have hsum : w.val 0 + ∑ j : Fin (k + 1), w.val j.succ = 1 := by
      rw [← Fin.sum_univ_succ]; exact w.property.2
    rw [show ∑ j : Fin (k + 1), w.val j.succ = 1 - w.val 0 by linarith, div_self hpos.ne']⟩

private def capConeFun {k : ℕ} (Y : Set (UnitSphereE E)) (y0 : UnitSphereE E)
    (hdiam : ∀ y ∈ Y, ‖y.val - y0.val‖ ≤ (1 : ℝ) / 4)
    (s : SingSimplex k (UnitSphereE E)) (hs : SingSimplexIn (sphericalCapUnion Y) s)
    (w : StdSimplex (k + 1)) : UnitSphereE E :=
  if hw : w.val 0 < 1 then
    let u := s (capProjSimplex w hw)
    let v : E := (1 - w.val 0) • u.val - w.val 0 • y0.val
    ⟨‖v‖⁻¹ • v, by
      obtain ⟨y, hy, huy⟩ := hs ⟨capProjSimplex w hw, rfl⟩
      have hge := cap_combo_norm_ge (cap_inner_le_three_quarters (hdiam y hy) huy)
        (w.property.1 0) (le_of_lt hw)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (by linarith)]⟩
  else ⟨-y0.val, by rw [norm_neg, y0.property]⟩

private lemma capConeFun_continuous {k : ℕ} (Y : Set (UnitSphereE E)) (y0 : UnitSphereE E)
    (hdiam : ∀ y ∈ Y, ‖y.val - y0.val‖ ≤ (1 : ℝ) / 4)
    (s : SingSimplex k (UnitSphereE E)) (hs : SingSimplexIn (sphericalCapUnion Y) s) :
    Continuous (capConeFun Y y0 hdiam s hs) := by
  rw [continuous_iff_continuousAt]; intro w
  by_cases hw : w.val 0 < 1
  · have hnhds : { x : StdSimplex (k + 1) | x.val 0 < 1 } ∈ nhds w :=
      (isOpen_lt ((continuous_apply (0 : Fin (k + 2))).comp continuous_subtype_val) continuous_const).mem_nhds hw
    have hcont_on : ContinuousOn (fun x : StdSimplex (k + 1) =>
        fun j : Fin (k + 1) => x.val j.succ / (1 - x.val 0)) { x | x.val 0 < 1 } :=
      continuousOn_pi.mpr fun j => ContinuousOn.div
        (((continuous_apply j.succ).comp continuous_subtype_val).continuousOn)
        ((continuous_const.sub ((continuous_apply 0).comp continuous_subtype_val)).continuousOn)
        (fun x hx => sub_ne_zero.mpr (ne_of_gt hx))
    have hproj_at : ContinuousAt (fun x : StdSimplex (k + 1) =>
        if hx : x.val 0 < 1 then capProjSimplex x hx else capProjSimplex w hw) w := by
      have hind : Topology.IsInducing (Subtype.val : StdSimplex k → (Fin (k + 1) → ℝ)) := ⟨rfl⟩
      refine hind.continuousAt_iff.mpr ?_
      refine (hcont_on.continuousAt hnhds).congr ?_
      exact Filter.eventually_of_mem hnhds fun x hx => by
        have hx0 : x.val 0 < 1 := hx
        change (fun j : Fin (k + 1) => x.val j.succ / (1 - x.val 0)) =
          (if hx' : x.val 0 < 1 then capProjSimplex x hx' else capProjSimplex w hw).val
        rw [dif_pos hx0]; rfl
    have hv_at : ContinuousAt (fun x : StdSimplex (k + 1) =>
        (1 - x.val 0) • (s (if hx : x.val 0 < 1 then capProjSimplex x hx else capProjSimplex w hw)).val -
          x.val 0 • y0.val) w := by
      have hs1 := continuous_subtype_val.continuousAt.comp (s.continuous.continuousAt.comp hproj_at)
      have ht0 := ((continuous_apply (0 : Fin (k + 2))).comp continuous_subtype_val).continuousAt (x := w)
      exact ((continuousAt_const.sub ht0).smul hs1).sub (ht0.smul continuousAt_const)
    have hnv0 : ‖(1 - w.val 0) • (s (if hx : w.val 0 < 1 then capProjSimplex w hx else capProjSimplex w hw)).val -
        w.val 0 • y0.val‖ ≠ 0 := by
      simp only [dif_pos hw]
      obtain ⟨y, hy, huy⟩ := hs ⟨capProjSimplex w hw, rfl⟩
      have hge := cap_combo_norm_ge (cap_inner_le_three_quarters (hdiam y hy) huy) (w.property.1 0) (le_of_lt hw)
      linarith
    have hindE : Topology.IsInducing (Subtype.val : UnitSphereE E → E) := ⟨rfl⟩
    refine hindE.continuousAt_iff.mpr ?_
    refine ((hv_at.norm.inv₀ hnv0).smul hv_at).congr ?_
    exact Filter.eventually_of_mem hnhds fun x hx => by
      have hx0 : x.val 0 < 1 := hx
      change ‖(1 - x.val 0) • (s (if hx' : x.val 0 < 1 then capProjSimplex x hx' else capProjSimplex w hw)).val -
          x.val 0 • y0.val‖⁻¹ •
        ((1 - x.val 0) • (s (if hx' : x.val 0 < 1 then capProjSimplex x hx' else capProjSimplex w hw)).val -
          x.val 0 • y0.val) = (capConeFun Y y0 hdiam s hs x).val
      dsimp only [capConeFun]; simp only [dif_pos hx0]
  · have hw1 : w.val 0 = 1 := by
      have hsum := w.property.2; rw [Fin.sum_univ_succ] at hsum
      have hrest : 0 ≤ ∑ j : Fin (k + 1), w.val j.succ := Finset.sum_nonneg fun j _ => w.property.1 j.succ
      linarith
    rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε / 16, by linarith, fun x hx => ?_⟩
    have hdist_val : dist (capConeFun Y y0 hdiam s hs x) (capConeFun Y y0 hdiam s hs w) =
        ‖(capConeFun Y y0 hdiam s hs x).val - (-y0.val)‖ := by
      simp only [capConeFun, dif_neg hw, Subtype.dist_eq, dist_eq_norm]
    rw [hdist_val]
    by_cases hx1 : x.val 0 < 1
    · simp only [capConeFun, dif_pos hx1]
      obtain ⟨y, hy, huy⟩ := hs ⟨capProjSimplex x hx1, rfl⟩
      have hbd := cap_combo_dist_pole (cap_inner_le_three_quarters (hdiam y hy) huy)
        (x.property.1 0) (le_of_lt hx1)
      have h0 : |x.val 0 - 1| < ε / 16 := by
        rw [← hw1, ← Real.dist_eq]
        exact lt_of_le_of_lt (dist_le_pi_dist x.val w.val 0) (by simpa [Subtype.dist_eq] using hx)
      rw [abs_lt] at h0; linarith
    · simp only [capConeFun, dif_neg hx1, sub_self, norm_zero]; exact hε

private def capConeSimplex {k : ℕ} (Y : Set (UnitSphereE E)) (y0 : UnitSphereE E)
    (hdiam : ∀ y ∈ Y, ‖y.val - y0.val‖ ≤ (1 : ℝ) / 4)
    (s : SingSimplex k (UnitSphereE E)) (hs : SingSimplexIn (sphericalCapUnion Y) s) :
    SingSimplex (k + 1) (UnitSphereE E) :=
  ⟨capConeFun Y y0 hdiam s hs, capConeFun_continuous Y y0 hdiam s hs⟩

private lemma capConeSimplex_in {k : ℕ} (Y : Set (UnitSphereE E)) (y0 : UnitSphereE E)
    (hy0 : y0 ∈ Y) (hdiam : ∀ y ∈ Y, ‖y.val - y0.val‖ ≤ (1 : ℝ) / 4)
    (s : SingSimplex k (UnitSphereE E)) (hs : SingSimplexIn (sphericalCapUnion Y) s) :
    SingSimplexIn (sphericalCapUnion Y) (capConeSimplex Y y0 hdiam s hs) := by
  rintro _ ⟨w, rfl⟩
  change capConeFun Y y0 hdiam s hs w ∈ sphericalCapUnion Y
  by_cases hw : w.val 0 < 1
  · simp only [capConeFun, dif_pos hw]
    obtain ⟨y, hy, huy⟩ := hs ⟨capProjSimplex w hw, rfl⟩
    exact ⟨y, hy, cap_combo_inner_le (hdiam y hy) huy (w.property.1 0) (le_of_lt hw)⟩
  · simp only [capConeFun, dif_neg hw]
    exact ⟨y0, hy0, by rw [inner_neg_right, real_inner_self_eq_norm_sq, y0.property, one_pow]; norm_num⟩

private lemma capConeSimplex_face_zero {k : ℕ} (Y : Set (UnitSphereE E)) (y0 : UnitSphereE E)
    (hdiam : ∀ y ∈ Y, ‖y.val - y0.val‖ ≤ (1 : ℝ) / 4)
    (s : SingSimplex k (UnitSphereE E)) (hs : SingSimplexIn (sphericalCapUnion Y) s) :
    singFace 0 (capConeSimplex Y y0 hdiam s hs) = s := by
  ext w; change (capConeFun Y y0 hdiam s hs (stdFaceMap 0 w)).val = (s w).val
  have h0 : (stdFaceMap 0 w).val 0 = 0 := by simp [stdFaceMap, Fin.insertNth_apply_same]
  have hlt : (stdFaceMap 0 w).val 0 < 1 := by linarith
  have hproj : capProjSimplex (stdFaceMap 0 w) hlt = w := by
    ext j; simp [capProjSimplex, h0, stdFaceMap, Fin.insertNth_apply_succAbove]
  dsimp only [capConeFun]
  rw [dif_pos hlt]
  simp only [hproj, h0, sub_zero, one_smul, zero_smul, (s w).property, inv_one]

private lemma capConeSimplex_face_succ {k : ℕ} (Y : Set (UnitSphereE E)) (y0 : UnitSphereE E)
    (hdiam : ∀ y ∈ Y, ‖y.val - y0.val‖ ≤ (1 : ℝ) / 4)
    (s : SingSimplex (k + 1) (UnitSphereE E)) (hs : SingSimplexIn (sphericalCapUnion Y) s)
    (i : Fin (k + 2)) :
    singFace i.succ (capConeSimplex Y y0 hdiam s hs) =
      capConeSimplex Y y0 hdiam (singFace i s) (fun _ ⟨w, hw⟩ => hs ⟨stdFaceMap i w, hw⟩) := by
  ext w; change (capConeFun Y y0 hdiam s hs (stdFaceMap i.succ w)).val =
    (capConeFun Y y0 hdiam (singFace i s) (fun _ ⟨w', hw'⟩ => hs ⟨stdFaceMap i w', hw'⟩) w).val
  have h0 : (stdFaceMap i.succ w).val 0 = w.val 0 := by
    have hsucc : i.succ.succAbove 0 = 0 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos i), Fin.castSucc_zero]
    change Fin.insertNth (α := fun _ => ℝ) i.succ (0 : ℝ) w.val 0 = w.val 0
    rw [← hsucc, Fin.insertNth_apply_succAbove]
  by_cases hw : w.val 0 < 1
  · have hw' : (stdFaceMap i.succ w).val 0 < 1 := by linarith
    have hproj : capProjSimplex (stdFaceMap i.succ w) hw' = stdFaceMap i (capProjSimplex w hw) := by
      ext j
      change (stdFaceMap i.succ w).val j.succ / (1 - (stdFaceMap i.succ w).val 0) =
        Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) (capProjSimplex w hw).val j
      rw [h0]
      by_cases hj : j = i
      · subst hj
        change Fin.insertNth (α := fun _ => ℝ) j.succ (0 : ℝ) w.val j.succ / (1 - w.val 0) =
          Fin.insertNth (α := fun _ => ℝ) j (0 : ℝ) (capProjSimplex w hw).val j
        rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, zero_div]
      · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hj
        have hstep : i.succ.succAbove x.succ = (i.succAbove x).succ := by
          ext
          by_cases hlt : x.castSucc < i
          · have hlt' : x.succ.castSucc < i.succ := by
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt', Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
          · have hge' : i.succ ≤ x.succ.castSucc := by
              simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, not_lt] at hlt ⊢; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hge', Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]
        change Fin.insertNth (α := fun _ => ℝ) i.succ (0 : ℝ) w.val (i.succAbove x).succ / (1 - w.val 0) =
          Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) (capProjSimplex w hw).val (i.succAbove x)
        rw [← hstep, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        rfl
    dsimp only [capConeFun]
    rw [dif_pos hw', dif_pos hw]
    dsimp only
    rw [hproj, h0]
    rfl
  · dsimp only [capConeFun]
    rw [dif_neg (by linarith : ¬ (stdFaceMap i.succ w).val 0 < 1), dif_neg hw]

private lemma capConeSimplex_zero_face_one (Y : Set (UnitSphereE E)) (y0 : UnitSphereE E)
    (hdiam : ∀ y ∈ Y, ‖y.val - y0.val‖ ≤ (1 : ℝ) / 4)
    (s : SingSimplex 0 (UnitSphereE E)) (hs : SingSimplexIn (sphericalCapUnion Y) s) :
    singFace 1 (capConeSimplex Y y0 hdiam s hs) =
      ContinuousMap.const _ ⟨-y0.val, by rw [norm_neg, y0.property]⟩ := by
  ext w; change (capConeFun Y y0 hdiam s hs (stdFaceMap 1 w)).val = -y0.val
  have h1 : (stdFaceMap 1 w).val 0 = 1 := by
    have hsum := (stdFaceMap 1 w).property.2; rw [Fin.sum_univ_two] at hsum
    have hz : (stdFaceMap 1 w).val 1 = 0 := by simp [stdFaceMap, Fin.insertNth_apply_same]
    linarith
  simp [capConeFun, dif_neg (by linarith : ¬ (stdFaceMap 1 w).val 0 < 1)]

/-- Explicit `SingContractible` witness for any cap union `sphericalCapUnion Y` with `diam(Y) <= 1/4`. -/
def sphericalCapUnion_singContractible (p : ℕ) (Y : Set (UnitSphereE E)) (y0 : UnitSphereE E)
    (hy0 : y0 ∈ Y) (hdiam : ∀ y ∈ Y, ‖y.val - y0.val‖ ≤ (1 : ℝ) / 4) :
    SingContractible p (sphericalCapUnion Y) where
  pt := ⟨-y0.val, by rw [norm_neg, y0.property]⟩
  pt_mem := ⟨y0, hy0, by rw [inner_neg_right, real_inner_self_eq_norm_sq, y0.property, one_pow]; norm_num⟩
  cone k := Finsupp.linearCombination (ZMod p) fun s =>
    if hs : SingSimplexIn (sphericalCapUnion Y) s then
      Finsupp.single (capConeSimplex Y y0 hdiam s hs) (1 : ZMod p)
    else 0
  cone_in k c hc := by
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine singChainIn_sum c.support _ fun s hs => ?_
    rw [← mul_one (c s), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
    apply singChainIn_smul
    simp only [Finsupp.linearCombination_single, one_smul, dif_pos (hc s hs)]
    exact singChainIn_single (capConeSimplex_in Y y0 hy0 hdiam s (hc s hs)) 1
  diff_cone_zero c hc := by
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, Finset.sum_smul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← mul_one (c s), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul,
      smul_assoc, ← smul_sub]; congr 1
    simp [dif_pos (hc s hs), singDiff, simpDiff_single, Fin.sum_univ_two,
      capConeSimplex_face_zero, capConeSimplex_zero_face_one, singAug, simpAug_single, sub_eq_add_neg]
  diff_cone_succ k c hc := by
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, map_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← mul_one (c s), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul,
      map_smul, ← smul_sub]; congr 1
    have hsi := hc s hs
    simp only [Finsupp.linearCombination_single, one_smul, dif_pos hsi, singDiff, simpDiff_single]
    rw [Fin.sum_univ_succ, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [Fin.val_zero, pow_zero, one_smul, capConeSimplex_face_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfi : SingSimplexIn (sphericalCapUnion Y) (singFace i s) :=
      fun _ ⟨w, hw⟩ => hsi ⟨stdFaceMap i w, hw⟩
    rw [map_smul, Finsupp.linearCombination_single, one_smul, dif_pos hfi,
      capConeSimplex_face_succ, ← neg_smul]
    congr 1; simp only [Fin.val_succ, pow_succ]; ring

/-- Explicit `SingContractible` witness for a single spherical cap `{u ∈ S(E) : ⟨y0, u⟩ ≤ 1 / 2}`. -/
def sphericalCap_singContractible (p : ℕ) (y0 : UnitSphereE E) :
    SingContractible p (sphericalCap y0) := by
  have heq : sphericalCap y0 = sphericalCapUnion ({y0} : Set (UnitSphereE E)) := by
    ext u; simp [sphericalCap, sphericalCapUnion]
  rw [heq]
  exact sphericalCapUnion_singContractible p {y0} y0 rfl (by rintro _ rfl; simp)

end SphericalCap

end BlagojevicTverberg
end
