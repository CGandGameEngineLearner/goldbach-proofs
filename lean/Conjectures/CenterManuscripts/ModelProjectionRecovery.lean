import Mathlib

/-!
Model projection recovery. E005-CM-010, attempt 1.
The dimension count and plane maximality arguments are adapted from the
official PlaneSingularBudget and ModelBirationalGenus sources respectively.
All other steps use Mathlib and the hypotheses in the statement below.
-/

-- Recover a coordinate using two spaces of degree strictly below n.
-- dimV reproduced from official PlaneSingularBudget.lean lines 5–42 (refs724).

noncomputable section
namespace Recovery
open MvPolynomial Module
variable {K : Type} [Field K]
abbrev Pt (K : Type) := Fin 2 → K
abbrev R (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev V (K : Type) [Field K] (n : ℕ) := restrictTotalDegree (Fin 2) K n

lemma dimV (K : Type) [Field K] (n : ℕ) :
    2 * finrank K (V K n) = (n + 2) * (n + 1) := by
  let I := {m : Fin 2 →₀ ℕ | (m.sum fun _ e => e) ≤ n}
  have hi (m : Fin 2 →₀ ℕ) : m ∈ I ↔ m 0 + m 1 ≤ n := by
    simp [I, Finsupp.sum_fintype, Fin.sum_univ_two]
  let f : I → Σ i : Fin (n+2), Fin i.val := fun m =>
    ⟨⟨m.val 0 + m.val 1 + 1, by have := (hi _).mp m.property; omega⟩,
     ⟨m.val 0, by dsimp; omega⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have h1 := congrArg (fun x => x.1.val) h
      have h2 := congrArg (fun x => x.2.val) h
      dsimp [f] at h1 h2
      apply Subtype.ext
      ext i
      fin_cases i <;> simp <;> omega
    · rintro ⟨⟨i,hi'⟩,⟨j,hj⟩⟩
      change j < i at hj
      let m := Finsupp.equivFunOnFinite.symm (![j,i-j-1] : Fin 2 → ℕ)
      have m0 : m 0 = j := by simp [m]
      have m1 : m 1 = i-j-1 := by simp [m]
      refine ⟨⟨m, (hi _).mpr (by omega)⟩, ?_⟩
      apply Sigma.ext
      · apply Fin.ext; dsimp [f]; omega
      · apply (Fin.heq_ext_iff (by dsimp [f]; omega)).mpr; exact m0
  change 2 * finrank K (restrictSupport K I) = _
  rw [finrank_eq_nat_card_basis (basisRestrictSupport K I),
    Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), mul_comm, Finset.sum_range_id_mul_two]
  rfl

variable {T : Type} {n : ℕ}
def space (s : Fin n → T → K) (k : ℕ) :=
  Submodule.span K (Set.range (fun j : Fin k → Fin n => fun u : T => ∏ i, s (j i) u))

lemma step {s : Fin n → T → K} {a b : T → K} {k : ℕ}
    (ha : a ∈ space s 1) (hb : b ∈ space s k) : a * b ∈ space s (k+1) := by
  unfold space at ha hb
  induction ha using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      apply Submodule.subset_span
      refine ⟨Fin.cons (i 0) j, ?_⟩
      funext u
      simp [Fin.prod_univ_succ]

def E (f : T → Fin 2 → K) : R K →ₗ[K] (T → K) :=
  LinearMap.pi fun u => (aeval (R := K) (f u)).toLinearMap

lemma low {s : Fin n → T → K} {f : T → Fin 2 → K}
    (one : (1 : T → K) ∈ space s 1)
    (coords : ∀ i, (fun u => f u i) ∈ space s 1)
    (k : ℕ) (p : R K) (hp : p.totalDegree ≤ k) : E f p ∈ space s k := by
  classical
  have mon : ∀ d c, ∀ j : ℕ, (monomial d c : R K).totalDegree ≤ j →
      E f (monomial d c) ∈ space s j := by
    apply induction_on_monomial (motive := fun q : R K => ∀ j : ℕ, q.totalDegree ≤ j →
      E f q ∈ space s j)
    · intro c j hjc
      clear hjc
      have h : (1 : T → K) ∈ space s j := by
        induction j with
        | zero =>
          apply Submodule.subset_span
          exact ⟨Fin.elim0, by ext; simp⟩
        | succ j ih => simpa using step one ih
      have eq : E f (C c) = c • (1 : T → K) := by
        funext u
        change aeval (f u) (C c) = c * (1 : K)
        simp
      rw [eq]
      exact Submodule.smul_mem _ _ h
    · intro q i ih j hj
      by_cases h : q = 0
      · simp [h]
      rw [totalDegree_mul_of_isDomain h (X_ne_zero _), totalDegree_X] at hj
      cases j with
      | zero => omega
      | succ j =>
        have eq : E f (q * X i) = (fun u => f u i) * E f q := by
          funext u
          change aeval (f u) (q * X i) = f u i * aeval (f u) q
          simp [mul_comm]
        rw [eq]
        exact step (coords i) (ih j (by omega))
  rw [p.as_sum, map_sum]
  exact Submodule.sum_mem _ fun d hd =>
    mon d _ k ((totalDegree_monomial_le _ _).trans ((le_totalDegree hd).trans hp))

theorem recover {s : Fin n → T → K} {f : T → Fin 2 → K} {a : T → K}
    (hn : 0 < n) (one : (1 : T → K) ∈ space s 1)
    (coords : ∀ i, (fun u => f u i) ∈ space s 1) (ha : a ∈ space s 1)
    (rank : finrank K (space s n) = n*n)
    (minimal : ∀ h : R K, h.totalDegree < n → (∀ u, aeval (f u) h = 0) → h = 0) :
    ∃ p q : R K, p.totalDegree < n ∧ q.totalDegree < n ∧
      (∃ u, aeval (f u) q ≠ 0) ∧ ∀ u, aeval (f u) p = a u * aeval (f u) q := by
  classical
  let _ : FiniteDimensional K (space s n) := by unfold space; exact Module.Finite.span_of_finite K (Set.finite_range _)
  let W := V K (n-1)
  have small (x : W) : x.val.totalDegree ≤ n-1 := (mem_restrictTotalDegree _ _ _).mp x.property
  have lift (b : T → K) (hb : b ∈ space s 1) (x : W) :
      b * E f x.val ∈ space s n := by
    simpa only [Nat.sub_add_cancel hn] using step hb (low one coords _ _ (small x))
  let A : W × W →ₗ[K] space s n := {
    toFun := fun x => ⟨E f x.1.val - a * E f x.2.val,
      Submodule.sub_mem _ (by simpa using lift 1 one x.1) (lift a ha x.2)⟩
    map_add' := by intros; apply Subtype.ext; simp [mul_add]; abel
    map_smul' := by intros; apply Subtype.ext; simp [smul_sub] }
  have lt : finrank K (space s n) < finrank K (W × W) := by
    rw [rank, finrank_prod, ← two_mul, dimV]
    rw [show n-1+2 = n+1 by omega, Nat.sub_add_cancel hn]
    nlinarith
  obtain ⟨⟨p,q⟩,h,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A) lt)
  have eq : E f p.val - a * E f q.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp h)
  have e : ∀ u, aeval (f u) p.val = a u * aeval (f u) q.val :=
    fun u => congrFun (sub_eq_zero.mp eq) u
  have sp := small p
  have sq := small q
  refine ⟨p.val,q.val,by omega,by omega,?_,e⟩
  by_contra! hz
  apply hne
  exact Prod.ext (Subtype.ext (minimal _ (by omega : p.val.totalDegree < n)
    (fun u => by rw [e, hz, mul_zero]))) (Subtype.ext (minimal _ (by omega : q.val.totalDegree < n) hz))

end Recovery

namespace Recovery
open Module MvPolynomial
variable {K T : Type} [Field K] {n : ℕ}
lemma two (s : Fin n → T → K) (hn : 0 < n)
    (h : finrank K (space s 2) = 2*n) : 1 < n := by
  classical
  have b : finrank K (space s 2) ≤ Fintype.card (Fin 2 → Fin n) :=
    finrank_range_le_card (R := K) (fun j : Fin 2 → Fin n => fun u : T => ∏ i, s (j i) u)
  rw [h,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at b
  by_contra! he
  have : n = 1 := by omega
  simp [this] at b

lemma gen (s : Fin n → T → K) (i : Fin n) : s i ∈ space s 1 := by
  apply Submodule.subset_span
  exact ⟨fun _ => i, by ext; simp⟩

lemma lin (s : Fin n → T → K) (x : Fin n → K) :
    (fun u => ∑ i, x i * s i u) ∈ space s 1 := by
  have e : (fun u => ∑ i, x i * s i u) = ∑ i, x i • s i := by
    ext; simp [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (gen s i)
end Recovery
end

-- Identify the prime ideal on the image of a principal open.
noncomputable section
namespace RecoveryGeometry
open MvPolynomial
variable {K T : Type} [Field K] [IsAlgClosed K]
abbrev P (K : Type) [Field K] := MvPolynomial (Fin 2) K

lemma onOpen {l d h : P K} (hi : Irreducible l)
    (u : Fin 2 → K) (hu : aeval u l = 0) (hd : aeval u d ≠ 0)
    (hz : ∀ v : Fin 2 → K, aeval v l = 0 → aeval v d ≠ 0 → aeval v h = 0) :
    l ∣ h := by
  have hp := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  have div : l ∣ d * h := by
    rw [← Ideal.mem_span_singleton, ← hp.radical,
      ← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
    intro v hv
    have hv' := mem_zeroLocus_iff.mp hv l (Ideal.subset_span (Set.mem_singleton l))
    rw [map_mul]
    by_cases e : aeval v d = 0
    · rw [e, zero_mul]
    · rw [hz v hv' e, mul_zero]
  apply (hi.prime.dvd_or_dvd div).resolve_left
  rintro ⟨b,rfl⟩
  exact hd (by rw [map_mul, hu, zero_mul])

-- max_over_plane adapted from GenericCharts in refs724/ModelBirationalGenus.lean.
omit [IsAlgClosed K] in
lemma max_over_plane {p : P K} (hi : Irreducible p) {J : Ideal (P K)}
    [J.IsPrime] (h : Ideal.span {p} < J) : J.IsMaximal := by
  let I : Ideal (P K) := Ideal.span {p}
  have : I.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  let π := Ideal.Quotient.mk I
  have sur : Function.Surjective π := Ideal.Quotient.mk_surjective
  have dim : ringKrullDim (P K ⧸ I) ≤ 1 := by
    have hh := ringKrullDim_succ_le_of_surjective π sur
      (mem_nonZeroDivisors_of_ne_zero hi.ne_zero)
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton p)))
    apply ENat.WithBot.add_le_add_one_right_iff.mp
    simpa [P,show (2 : WithBot ℕ∞) = 1 + 1 by norm_num] using hh
  have small : Ring.KrullDimLE 1 (P K ⧸ I) := Ring.krullDimLE_iff.mpr (by simpa using dim)
  have ker : RingHom.ker π = I := Ideal.mk_ker
  have hle : RingHom.ker π ≤ J := ker.trans_le h.le
  have eq : Ideal.comap π (Ideal.map π J) = J :=
    (Ideal.comap_map_of_surjective' _ sur _).trans (sup_eq_left.mpr hle)
  have e : Ideal.map π J ≠ ⊥ := by
    intro z
    rw [z] at eq
    exact h.ne (ker.symm.trans eq)
  have : (Ideal.map π J).IsMaximal := Ring.krullDimLE_one_iff_of_noZeroDivisors.mp
    small _ e (Ideal.map_isPrime_of_surjective sur hle)
  exact eq ▸ Ideal.comap_isMaximal_of_surjective π sur (K := Ideal.map π J)

lemma equation {J : Ideal (P K)} [J.IsPrime] {g : P K} {n : ℕ}
    (hn : 1 < n) (deg : g.totalDegree = n) (hg : g ∈ J)
    (minimal : ∀ h : P K, h.totalDegree < n → h ∈ J → h = 0) :
    Irreducible g ∧ J = Ideal.span {g} := by
  have gn : g ≠ 0 := by
    intro e
    rw [e,totalDegree_zero] at deg
    omega
  have unit (p : P K) (hp : p ≠ 0) (h : p.totalDegree = 0) : IsUnit p := by
    rw [totalDegree_eq_zero_iff_eq_C.mp h] at hp ⊢
    apply IsUnit.map
    exact isUnit_iff_ne_zero.mpr (fun e => hp (by rw [e,map_zero]))
  have ir : Irreducible g := by
    constructor
    · intro h
      have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp h).2
      omega
    · intro a b e
      rw [e] at gn deg hg
      have ⟨ha,hb⟩ := mul_ne_zero_iff.mp gn
      rw [totalDegree_mul_of_isDomain ha hb] at deg
      rcases Ideal.IsPrime.mem_or_mem (inferInstance : J.IsPrime) hg with h|h
      · right
        exact unit b hb (by have := mt (fun h' => minimal a h' h) ha; omega)
      · left
        exact unit a ha (by have := mt (fun h' => minimal b h' h) hb; omega)
  refine ⟨ir, ?_⟩
  have le : Ideal.span {g} ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg)
  rcases le.eq_or_lt with eq|lt
  · exact eq.symm
  obtain ⟨z,hz⟩ := eq_vanishingIdeal_singleton_of_isMaximal K (max_over_plane ir lt)
  have hz' : X 0 - C (z 0) ∈ J := by
    rw [hz, mem_vanishingIdeal_singleton_iff]
    simp
  have eq := minimal _ ((totalDegree_sub _ _).trans_lt (by simp [hn])) hz'
  have e := congrArg (fun p : P K => p.totalDegree) (sub_eq_zero.mp eq)
  simp at e

end RecoveryGeometry

namespace RecoveryGeometry
open MvPolynomial
variable {K : Type} [Field K] [IsAlgClosed K]
def regular (l d : P K) (a : (Fin 2 → K) → K) :=
  ∃ b c : P K, ∀ u, aeval u l = 0 → aeval u d ≠ 0 →
    aeval u c ≠ 0 ∧ a u * aeval u c = aeval u b

omit [IsAlgClosed K] in
lemma closed {l d : P K} {f : (Fin 2 → K) → Fin 2 → K}
    (hf : ∀ i, regular l d (fun u => f u i)) (p : P K) :
    regular l d (fun u => aeval (f u) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a,1,fun u _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,h⟩ := hp
    obtain ⟨c,e,g⟩ := hq
    refine ⟨a * e + c * b, b * e, ?_⟩
    intro u hu hd
    obtain ⟨hb,ha⟩ := h u hu hd
    obtain ⟨he,hc⟩ := g u hu hd
    simp only [map_mul,map_add]
    refine ⟨mul_ne_zero hb he, ?_⟩
    rw [← ha, ← hc]
    ring
  | mul_X p i hp =>
    obtain ⟨a,b,h⟩ := hp
    obtain ⟨c,e,g⟩ := hf i
    refine ⟨a * c, b * e, ?_⟩
    intro u hu hd
    obtain ⟨hb,ha⟩ := h u hu hd
    obtain ⟨he,hc⟩ := g u hu hd
    simp only [map_mul,aeval_X]
    refine ⟨mul_ne_zero hb he, ?_⟩
    rw [← ha, ← hc]
    ring

def rel (l d : P K) (f : (Fin 2 → K) → Fin 2 → K) :=
  vanishingIdeal K (f '' {u | aeval u l = 0 ∧ aeval u d ≠ 0})

lemma primeRel {l d : P K} {f : (Fin 2 → K) → Fin 2 → K}
    (hf : ∀ i, regular l d (fun u => f u i)) (hi : Irreducible l)
    (u : Fin 2 → K) (hu : aeval u l = 0) (hd : aeval u d ≠ 0) :
    (rel l d f).IsPrime := by
  have mem (p : P K) : p ∈ rel l d f ↔ ∀ v, aeval v l = 0 → aeval v d ≠ 0 →
      aeval (f v) p = 0 := by
    rw [rel,mem_vanishingIdeal_iff]
    exact ⟨fun h v hv he => h _ ⟨v,⟨hv,he⟩,rfl⟩, by
      rintro h _ ⟨v,⟨hv,he⟩,rfl⟩; exact h v hv he⟩
  have kill (p a b : P K) (h : ∀ v, aeval v l = 0 → aeval v d ≠ 0 →
      aeval v b ≠ 0 ∧ aeval (f v) p * aeval v b = aeval v a) (div : l ∣ a) :
      p ∈ rel l d f := by
    rw [mem]
    rintro v hv he
    obtain ⟨c,rfl⟩ := div
    obtain ⟨hb,ha⟩ := h v hv he
    rw [map_mul,hv,zero_mul] at ha
    exact (mul_eq_zero.mp ha).resolve_right hb
  constructor
  · intro e
    have h := (mem 1).mp (by rw [e]; trivial) u hu hd
    simp at h
  · intro p q h
    obtain ⟨a,b,hp⟩ := closed hf p
    obtain ⟨c,e,hq⟩ := closed hf q
    have div : l ∣ a * c := by
      apply onOpen hi u hu hd
      intro v hv he
      have z := (mem _).mp h v hv he
      rw [map_mul] at z
      rw [map_mul, ← (hp v hv he).2, ← (hq v hv he).2, mul_mul_mul_comm, z, zero_mul]
    exact (hi.prime.dvd_or_dvd div).imp (kill p a b hp) (kill q c e hq)

end RecoveryGeometry
end

-- Descend both polynomials using minimal denominator support.
noncomputable section
namespace RecoveryDescent
open MvPolynomial
abbrev K := AlgebraicClosure ℚ
abbrev P := MvPolynomial (Fin 2) K
abbrev Q := MvPolynomial (Fin 2) ℚ
abbrev G := K ≃ₐ[ℚ] K
def conj (σ : G) (p : P) := MvPolynomial.map σ.toRingEquiv.toRingHom p

lemma fixed (p : P) (h : ∀ σ, conj σ p = p) :
    ∃ q : Q, MvPolynomial.map (algebraMap ℚ K) q = p := by
  apply (mem_range_map_iff_coeffs_subset (f := algebraMap ℚ K)).mpr
  intro c hc
  obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hc
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  have e := congrArg (fun t : P => t.coeff i) (h σ)
  rw [conj,coeff_map] at e
  exact e

theorem descend (W : P → P → Prop)
    (scale : ∀ c : K, ∀ p q, W p q → W (c • p) (c • q))
    (sub : ∀ p q a b, W p q → W a b → W (p-a) (q-b))
    (stable : ∀ σ p q, W p q → W (conj σ p) (conj σ q))
    (uniq : ∀ p q, W p q → q = 0 → p = 0)
    (start : ∃ p q, W p q ∧ q ≠ 0) :
    ∃ p q : Q, W (MvPolynomial.map (algebraMap ℚ K) p)
      (MvPolynomial.map (algebraMap ℚ K) q) ∧ MvPolynomial.map (algebraMap ℚ K) q ≠ 0 := by
  classical
  let good (n : ℕ) := ∃ p q, W p q ∧ q ≠ 0 ∧ q.support.card = n
  have ex : ∃ n, good n := by
    obtain ⟨p,q,h,hq⟩ := start
    exact ⟨_,p,q,h,hq,rfl⟩
  obtain ⟨p,q,h,hq,hmin⟩ := Nat.find_spec ex
  obtain ⟨i,hi⟩ : ∃ i, q.coeff i ≠ 0 := by
    by_contra! hz
    exact hq (by ext j; simp [hz])
  let a := (q.coeff i)⁻¹ • p
  let b := (q.coeff i)⁻¹ • q
  have hw : W a b := scale _ _ _ h
  have hb : b.coeff i = 1 := by simp [b,hi]
  have bn : b ≠ 0 := by intro e; rw [e] at hb; simp at hb
  have inv (σ : G) : conj σ b = b := by
    by_contra ne
    have e := sub _ _ _ _ (stable σ a b hw) hw
    have bound := Nat.find_min' ex (show good (conj σ b - b).support.card from
      ⟨_,_,e,sub_ne_zero.mpr ne,rfl⟩)
    have ss : (conj σ b - b).support ⊂ q.support := by
      constructor
      · intro j hj
        rw [mem_support_iff] at hj ⊢
        contrapose hj
        simp [conj,coeff_map,b,hj]
      · intro le
        have z := mem_support_iff.mp (le (mem_support_iff.mpr hi))
        simp [conj,coeff_map,hb] at z
    exact (Nat.not_lt_of_ge bound) ((Finset.card_lt_card ss).trans_eq hmin)
  have ia (σ : G) : conj σ a = a :=
    sub_eq_zero.mp (uniq _ _ (sub _ _ _ _ (stable σ a b hw) hw) (sub_eq_zero.mpr (inv σ)))
  obtain ⟨x,hx⟩ := fixed a ia
  obtain ⟨y,hy⟩ := fixed b inv
  exact ⟨x,y,by rw [hx,hy]; exact hw,by rw [hy]; exact bn⟩


lemma evalConj (σ : G) (p : P) (u : Fin 2 → K) :
    aeval (fun i => σ (u i)) (conj σ p) = σ (aeval u p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [conj]
  | add p q hp hq => simp only [conj,map_add] at *; rw [hp,hq]
  | mul_X p i hp => simp only [conj,map_mul,map_X,aeval_X] at *; rw [hp]

theorem rational {T : Type} (f : T → Fin 2 → K) (a : T → K) (n : ℕ)
    (minimal : ∀ h : P, h.totalDegree < n → (∀ u, aeval (f u) h = 0) → h = 0)
    (orbit : ∀ (σ : G) (u : T), ∃ v : T, f u = (fun i => σ (f v i)) ∧ a u = σ (a v))
    (start : ∃ p q : P, p.totalDegree < n ∧ q.totalDegree < n ∧
      (∃ u, aeval (f u) q ≠ 0) ∧ ∀ u, aeval (f u) p = a u * aeval (f u) q) :
    ∃ p q : Q, (∃ u, aeval (f u) (MvPolynomial.map (algebraMap ℚ K) q) ≠ 0) ∧
      ∀ u, aeval (f u) (MvPolynomial.map (algebraMap ℚ K) p) =
        a u * aeval (f u) (MvPolynomial.map (algebraMap ℚ K) q) := by
  let W := fun p q : P => p.totalDegree < n ∧ q.totalDegree < n ∧
    ∀ u, aeval (f u) p = a u * aeval (f u) q
  have ex : ∃ p q, W p q ∧ q ≠ 0 := by
    obtain ⟨p,q,hp,hq,⟨u,hu⟩,e⟩ := start
    exact ⟨p,q,⟨hp,hq,e⟩,fun h => hu (by rw [h,map_zero])⟩
  have scale : ∀ c : K, ∀ p q, W p q → W (c • p) (c • q) := by
    rintro c p q ⟨hp,hq,h⟩
    refine ⟨(totalDegree_smul_le _ _).trans_lt hp,(totalDegree_smul_le _ _).trans_lt hq,?_⟩
    intro u
    rw [map_smul,map_smul,h,smul_eq_mul,smul_eq_mul,mul_left_comm]
  have sub : ∀ p q x y, W p q → W x y → W (p-x) (q-y) := by
    rintro p q x y ⟨hp,hq,h⟩ ⟨hx,hy,g⟩
    refine ⟨(totalDegree_sub _ _).trans_lt (max_lt hp hx),
      (totalDegree_sub _ _).trans_lt (max_lt hq hy),?_⟩
    intro u
    rw [map_sub,map_sub,h,g,mul_sub]
  have stable : ∀ σ p q, W p q → W (conj σ p) (conj σ q) := by
    rintro σ p q ⟨hp,hq,h⟩
    have le (z : P) : (conj σ z).totalDegree ≤ z.totalDegree :=
      Finset.sup_mono (support_map_subset _ _)
    refine ⟨(le p).trans_lt hp,(le q).trans_lt hq,?_⟩
    intro u
    obtain ⟨v,hv,ha⟩ := orbit σ u
    rw [hv,ha,evalConj,evalConj,h,map_mul]
  have uniq : ∀ p q, W p q → q = 0 → p = 0 := by
    rintro p q ⟨hp,_,h⟩ rfl
    exact minimal _ hp fun u => by rw [h,map_zero,mul_zero]
  obtain ⟨p,q,⟨_,hq,h⟩,hne⟩ := descend W scale sub stable uniq ex
  refine ⟨p,q,?_,h⟩
  by_contra! hz
  exact hne (minimal _ hq hz)

end RecoveryDescent
end

-- Clear compositions and restrict both charts to compatible opens.
noncomputable section
namespace Charts
open MvPolynomial
abbrev K := AlgebraicClosure ℚ
abbrev Pt := Fin 2 → K
abbrev Q := MvPolynomial (Fin 2) ℚ
abbrev M := Q × (Fin 2 → Q)
def ev (p : Q) (x : Pt) := aeval x p
def act (p : M) (x : Pt) : Pt := fun i => ev (p.2 i) x / ev p.1 x
def domain (l : Q) (p : M) (x : Pt) := ev l x = 0 ∧ ev p.1 x ≠ 0

lemma clear (p : M) (h : Q) : ∃ a b : Q, ∀ x, ev p.1 x ≠ 0 →
    ev b x ≠ 0 ∧ ev a x = ev h (act p x) * ev b x := by
  induction h using MvPolynomial.induction_on with
  | C c => exact ⟨C c,1,fun x _ => by simp [ev]⟩
  | add h g ih ig =>
    obtain ⟨a,b,e⟩ := ih
    obtain ⟨c,d,f⟩ := ig
    refine ⟨a*d+c*b,b*d,fun x hx => ?_⟩
    obtain ⟨hb,ha⟩ := e x hx
    obtain ⟨hd,hc⟩ := f x hx
    unfold ev at *
    rw [map_add,map_mul,map_mul,map_mul,map_add,ha,hc]
    exact ⟨mul_ne_zero hb hd,by ring⟩
  | mul_X h i ih =>
    obtain ⟨a,b,e⟩ := ih
    refine ⟨a*p.2 i,b*p.1,fun x hx => ?_⟩
    obtain ⟨hb,ha⟩ := e x hx
    unfold ev at *
    rw [map_mul,map_mul,map_mul,aeval_X,ha]
    refine ⟨mul_ne_zero hb hx,?_⟩
    simp only [act,ev]
    field_simp

def shrink (p : M) (b : Q) : M := (p.1*b,fun i => p.2 i*b)
lemma cut (l : Q) (p q : M) :
    ∃ p' : M, (∀ x, domain l p' x ↔ domain l p x ∧ ev q.1 (act p x) ≠ 0) ∧
      ∀ x, domain l p' x → act p' x = act p x := by
  obtain ⟨a,b,e⟩ := clear p q.1
  refine ⟨shrink p a,?_,?_⟩
  · intro x
    have eq : ev (shrink p a).1 x = ev p.1 x * ev a x := map_mul _ _ _
    unfold domain
    rw [eq,mul_ne_zero_iff]
    by_cases h : ev p.1 x = 0
    · simp [h]
    simp [(e x h).2,(e x h).1,h]
  · intro x hx
    have h := hx.2
    simp only [shrink,ev,map_mul,mul_ne_zero_iff] at h
    funext i
    simp only [act,shrink,ev,map_mul]
    exact mul_div_mul_right _ _ h.2

def Dense (l w : Q) (p : M) :=
  ∀ h : Q, (∀ x, domain l p x → ev h (act p x) = 0) →
    ∀ y, ev w y = 0 → ev h y = 0

lemma transfer {l w : Q} {p : M} (dense : Dense l w p) (q : M)
    (h r : Q) (t : Pt → K)
    (ht : ∃ z : Q, ∀ y, t y = ev z y)
    (law : ∀ x, domain l p x → ev q.1 (act p x) ≠ 0 →
      ev h (act q (act p x)) = t (act p x) * ev r (act q (act p x))) :
    ∀ y, domain w q y → ev h (act q y) = t y * ev r (act q y) := by
  obtain ⟨z,hz⟩ := ht
  obtain ⟨a,b,e⟩ := clear q h
  obtain ⟨c,d,f⟩ := clear q r
  have eq (y : Pt) (hy : ev q.1 y ≠ 0) :
      ev (q.1 * (a*d-z*c*b)) y = 0 ↔ ev h (act q y) = t y * ev r (act q y) := by
    obtain ⟨hb,ha⟩ := e y hy
    obtain ⟨hd,hc⟩ := f y hy
    rw [hz]
    unfold ev at *
    simp only [map_mul,map_sub,ha,hc]
    rw [show aeval (act q y) h * aeval y b * aeval y d -
      aeval y z * (aeval (act q y) r * aeval y d) * aeval y b =
      (aeval (act q y) h - aeval y z * aeval (act q y) r) * aeval y b * aeval y d by ring]
    simp [mul_eq_zero,hy,hb,hd,sub_eq_zero]
  intro y hy
  apply (eq y hy.2).mp
  apply dense _ _ y hy.1
  intro x hx
  by_cases hq : ev q.1 (act p x) = 0
  · unfold ev at *
    rw [map_mul,hq,zero_mul]
  exact (eq _ hq).mpr (law x hx hq)

theorem sync {l w : Q} {p q : M} (dense : Dense l w p)
    (forward : ∀ x, domain l p x → ev w (act p x) = 0)
    (back : ∀ x, domain l p x → ev q.1 (act p x) ≠ 0 → act q (act p x) = x)
    (witness : ∃ x, domain l p x ∧ ev q.1 (act p x) ≠ 0) :
    ∃ p' q' : M, (∃ x, domain l p' x) ∧ (∃ y, domain w q' y) ∧
      (∀ x, domain l p' x → domain w q' (act p' x) ∧ act q' (act p' x) = x) ∧
      (∀ y, domain w q' y → domain l p' (act q' y) ∧ act p' (act q' y) = y) ∧
      ∀ x, domain l p' x → domain l p x ∧ act p' x = act p x := by
  have image : ∀ y, domain w q y → ev l (act q y) = 0 := by
    have e := transfer dense q l 1 (fun _ => 0) ⟨0,by simp [ev]⟩
      (fun x hx hq => by rw [back x hx hq,hx.1,zero_mul])
    simpa using e
  have inv (y : Pt) (hy : domain w q y) (hp : ev p.1 (act q y) ≠ 0) :
      act p (act q y) = y := by
    funext i
    apply (div_eq_iff hp).mpr
    apply transfer dense q (p.2 i) p.1 (fun z => z i) ⟨X i,by simp [ev]⟩ _ y hy
    intro x hx hq
    rw [back x hx hq]
    exact (div_mul_cancel₀ _ hx.2).symm
  obtain ⟨a,ha,ea⟩ := cut l p q
  obtain ⟨b,hb,eb⟩ := cut w q p
  obtain ⟨u,hu,hq⟩ := witness
  have left (x : Pt) (hx : domain l a x) : domain w b (act a x) ∧ act b (act a x) = x := by
    obtain ⟨h,h'⟩ := (ha x).mp hx
    rw [ea x hx]
    have e := back x h h'
    have m := (hb _).mpr ⟨⟨forward x h,h'⟩,by rw [e]; exact h.2⟩
    exact ⟨m,(eb _ m).trans e⟩
  have m := (ha u).mpr ⟨hu,hq⟩
  refine ⟨a,b,⟨u,m⟩,⟨_,(left u m).1⟩,left,?_,fun x h => ⟨((ha x).mp h).1,ea x h⟩⟩
  intro y hy
  obtain ⟨h,h'⟩ := (hb y).mp hy
  rw [eb y hy]
  have e := inv y h h'
  have v := (ha _).mpr ⟨⟨image y h,h'⟩,by rw [e]; exact h.2⟩
  exact ⟨v,(ea _ v).trans e⟩

end Charts
end

-- Represent integral equations by finite lists.
noncomputable section
namespace Charts
open MvPolynomial
abbrev A := List (ℤ × ℕ × ℕ)
abbrev ZP := MvPolynomial (Fin 2) ℤ
def poly (l : A) : ZP :=
  (l.map (fun t => C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2 : ℤ × ℕ × ℕ → ZP)).sum
def rat (p : ZP) : Q := MvPolynomial.map (Int.castRingHom ℚ) p
lemma encode (p : ZP) : ∃ l, poly l = p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨[(c,0,0)], by simp [poly]⟩
  | add p q hp hq =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact ⟨a++b,by simp [poly]⟩
  | mul_X p i hp =>
    obtain ⟨a,rfl⟩ := hp
    fin_cases i
    · refine ⟨a.map (fun t => (t.1,t.2.1+1,t.2.2)),?_⟩
      induction a with
      | nil => simp [poly]
      | cons t l ih =>
        simp only [List.map_cons,poly,List.sum_cons,pow_succ] at *
        rw [ih]
        simp
        ring
    · refine ⟨a.map (fun t => (t.1,t.2.1,t.2.2+1)),?_⟩
      induction a with
      | nil => simp [poly]
      | cons t l ih =>
        simp only [List.map_cons,poly,List.sum_cons,pow_succ] at *
        rw [ih]
        simp
        ring

lemma integral (p : Q) : ∃ (a : ℤ) (b : ZP), (a : ℚ) ≠ 0 ∧ rat b = C (a : ℚ) * p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c.den,C c.num,by exact_mod_cast c.den_ne_zero,?_⟩
    rw [rat,map_C,← map_mul,mul_comm]
    simp
  | add p q hp hq =>
    obtain ⟨a,b,ha,hb⟩ := hp
    obtain ⟨c,d,hc,hd⟩ := hq
    refine ⟨a*c,C c*b + C a*d,by rw [Int.cast_mul]; exact mul_ne_zero ha hc,?_⟩
    unfold rat at *
    rw [map_add,map_mul,map_mul,map_C,map_C,hb,hd,Int.cast_mul,map_mul]
    simp
    ring
  | mul_X p i hp =>
    obtain ⟨a,b,ha,hb⟩ := hp
    refine ⟨a,b*X i,ha,?_⟩
    unfold rat at *
    rw [map_mul,map_X,hb,mul_assoc]
end Charts
end

-- Combine the two denominators and transfer to the prescribed representation.
noncomputable section
namespace Charts
open MvPolynomial
abbrev Code := A × A × A
def unpack (p : Code) : M := (rat (poly p.1),![rat (poly p.2.1),rat (poly p.2.2)])

lemma pack (p : M) : ∃ c : Code, (∀ l x, domain l (unpack c) x ↔ domain l p x) ∧
    ∀ x, act (unpack c) x = act p x := by
  obtain ⟨a,b,ha,hb⟩ := integral p.1
  obtain ⟨c,d,hc,hd⟩ := integral (p.2 0)
  obtain ⟨e,f,he,hf⟩ := integral (p.2 1)
  obtain ⟨r,hr⟩ := encode (C c*C e*b)
  obtain ⟨s,hs⟩ := encode (C a*C e*d)
  obtain ⟨t,ht⟩ := encode (C a*C c*f)
  let code := (r,s,t)
  let z : ℚ := a*c*e
  have nz : z ≠ 0 := mul_ne_zero (mul_ne_zero ha hc) he
  have h0 : (unpack code).1 = C z*p.1 := by
    change rat (poly r) = _
    rw [hr]
    unfold rat at *
    simp only [map_mul,map_C,hb,z,Int.coe_castRingHom]
    ring
  have h1 (i : Fin 2) : (unpack code).2 i = C z*p.2 i := by
    fin_cases i
    · change rat (poly s) = C z*p.2 0
      rw [hs]
      unfold rat at *
      simp only [map_mul,map_C,hd,z,Int.coe_castRingHom]
      ring
    · change rat (poly t) = C z*p.2 1
      rw [ht]
      unfold rat at *
      simp only [map_mul,map_C,hf,z,Int.coe_castRingHom]
      ring
  have hn : algebraMap ℚ K z ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr nz
  refine ⟨code,?_,?_⟩
  · intro l x
    simp [domain,h0,ev,nz]
  · intro x
    funext i
    simp only [act,h1,h0,ev,map_mul,aeval_C]
    exact mul_div_mul_left _ _ hn

lemma intEv (p : ZP) (x : Pt) : ev (rat p) x = aeval x p := by
  change aeval x (MvPolynomial.map (algebraMap ℤ ℚ) p) = _
  rw [aeval_map_algebraMap]

lemma intEq (g : Q) : ∃ w : A, ∃ a : ℚ, a ≠ 0 ∧ g = C a * rat (poly w) := by
  obtain ⟨z,b,hz,hb⟩ := integral g
  obtain ⟨w,hw⟩ := encode b
  refine ⟨w,(z : ℚ)⁻¹,inv_ne_zero hz,?_⟩
  rw [hw,hb,← mul_assoc,← map_mul,inv_mul_cancel₀ hz,map_one,one_mul]

end Charts
end

noncomputable section
namespace Charts
open MvPolynomial RecoveryGeometry
abbrev PK := MvPolynomial (Fin 2) K
def base (h : Q) : PK := MvPolynomial.map (algebraMap ℚ K) h
lemma evalBase (h : Q) (u : Pt) : aeval u (base h) = ev h u :=
  aeval_map_algebraMap _ _ _
lemma degree {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (hi : Function.Injective φ) (h : MvPolynomial (Fin 2) R) :
    (MvPolynomial.map φ h).totalDegree = h.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective h hi]
lemma conjEv (h : Q) (σ : RecoveryDescent.G) (u : Pt) :
    ev h (fun i => σ (u i)) = σ (ev h u) := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [ev]
  | add p q hp hq => unfold ev at *; rw [map_add,hp,hq,map_add,map_add]
  | mul_X p i hp => unfold ev at *; rw [map_mul,hp,aeval_X,map_mul,map_mul,aeval_X]

variable {l : Q} {p : M} {T : Type} {x : T → Pt} {f : T → Pt}

lemma orbit (hx : ∀ u, domain l p (x u)) (onto : ∀ y, domain l p y → ∃ u, x u = y)
    (hf : ∀ u, act p (x u) = f u) (i : Fin 2) (σ : RecoveryDescent.G) (u : T) :
    ∃ v, f u = (fun j => σ (f v j)) ∧ x u i = σ (x v i) := by
  let y : Pt := fun j => σ.symm (x u j)
  have hy : domain l p y := by
    obtain ⟨a,b⟩ := hx u
    unfold domain y
    rw [conjEv,conjEv,a,map_zero]
    exact ⟨rfl,(map_ne_zero_iff _ σ.symm.injective).mpr b⟩
  obtain ⟨v,hv⟩ := onto y hy
  refine ⟨v,?_,by simp [hv,y]⟩
  funext j
  rw [← hf u,← hf v,hv]
  simp [act,y,conjEv]

def J (l : Q) (p : M) := rel (base l) (base p.1) (act p)
lemma member (l : Q) (p : M) (h : PK) :
    h ∈ J l p ↔ ∀ y, domain l p y → aeval (act p y) h = 0 := by
  rw [J,rel,mem_vanishingIdeal_iff]
  simp only [Set.forall_mem_image,Set.mem_ofPred_eq,evalBase,domain]

lemma prime (hi : Irreducible (base l)) (y : Pt) (hy : domain l p y) :
    (J l p).IsPrime := by
  apply primeRel _ hi y ((evalBase _ _).trans hy.1) (by rw [evalBase]; exact hy.2)
  intro i
  refine ⟨base (p.2 i),base p.1,?_⟩
  intro u _ hu
  rw [evalBase] at hu
  rw [evalBase,evalBase]
  exact ⟨hu,div_mul_cancel₀ _ hu⟩

theorem project {n : ℕ} (s : Fin n → T → K)
    (hi : Irreducible (base l)) (u₀ : T)
    (hx : ∀ u, domain l p (x u)) (onto : ∀ y, domain l p y → ∃ u, x u = y)
    (hf : ∀ u, act p (x u) = f u)
    (hn : 0 < n)
    (one : (1 : T → K) ∈ Recovery.space s 1)
    (coords : ∀ i, (fun u => f u i) ∈ Recovery.space s 1)
    (src : ∀ i, (fun u => x u i) ∈ Recovery.space s 1)
    (rank : ∀ k, 1 ≤ k → Module.finrank K (Recovery.space s k) = k*n)
    (g : Q) (dg : g.totalDegree = n) (hg : ∀ u, ev g (f u) = 0)
    (minimal : ∀ h : PK, h.totalDegree < n → (∀ u, aeval (f u) h = 0) → h = 0) :
    Irreducible (base g) ∧ ∃ q : M, Dense l g p ∧
      (∀ y, domain l p y → ev g (act p y) = 0) ∧
      (∀ y, domain l p y → ev q.1 (act p y) ≠ 0 → act q (act p y) = y) ∧
      (∃ y, domain l p y ∧ ev q.1 (act p y) ≠ 0) := by
  let _ : (J l p).IsPrime := prime hi _ (hx u₀)
  have fw (y : Pt) (hy : domain l p y) : ev g (act p y) = 0 := by
    obtain ⟨u,rfl⟩ := onto y hy
    rw [hf,hg]
  have gg : base g ∈ J l p := (member _ _ _).mpr fun y hy => (evalBase _ _).trans (fw y hy)
  have deg : (base g).totalDegree = n := (degree _ (algebraMap ℚ K).injective g).trans dg
  obtain ⟨ir,eq⟩ := equation (Recovery.two s hn (rank 2 (by decide))) deg gg (by
    intro h dh mh
    exact minimal h dh fun u => by rw [← hf]; exact (member _ _ _).mp mh _ (hx u))
  have den : Dense l g p := by
    intro h vanish y hy
    have m : base h ∈ J l p :=
      (member _ _ _).mpr fun z hz => (evalBase _ _).trans (vanish z hz)
    rw [eq,Ideal.mem_span_singleton] at m
    obtain ⟨c,hc⟩ := m
    rw [← evalBase,hc,map_mul,evalBase,hy,zero_mul]
  have rat (i : Fin 2) : ∃ a b : Q, (∃ u, ev b (f u) ≠ 0) ∧
      ∀ u, ev a (f u) = x u i * ev b (f u) := by
    obtain ⟨a,b,⟨v,hv⟩,e⟩ := RecoveryDescent.rational f (fun u => x u i) n minimal
      (orbit hx onto hf i) (Recovery.recover hn one coords (src i) (rank n hn) minimal)
    exact ⟨a,b,⟨v,by rw [← evalBase]; exact hv⟩,fun u => by rw [← evalBase,← evalBase]; exact e u⟩
  choose a b h e using rat
  let q : M := (b 0*b 1,![a 0*b 1,a 1*b 0])
  refine ⟨ir,q,den,fw,?_,?_⟩
  · intro y hy hq
    obtain ⟨v,rfl⟩ := onto y hy
    rw [hf] at hq ⊢
    funext i
    apply (div_eq_iff hq).mpr
    fin_cases i <;> simp [q,ev] <;> unfold ev at e <;> rw [e] <;> ring
  · have non (i : Fin 2) : base (b i) ∉ J l p := by
      obtain ⟨v,hv⟩ := h i
      intro m
      have z := (member _ _ _).mp m _ (hx v)
      rw [hf,evalBase] at z
      exact hv z
    by_contra! hz
    have m : base (b 0) * base (b 1) ∈ J l p := by
      apply (member _ _ _).mpr
      intro y hy
      rw [map_mul,evalBase,evalBase]
      exact (map_mul (aeval (act p y)) (b 0) (b 1)).symm.trans (hz y hy)
    exact ((inferInstance : (J l p).IsPrime).mem_or_mem m).elim (non 0) (non 1)
end Charts
end
noncomputable section
namespace Charts
open MvPolynomial
abbrev Pair := K × K
def vec (u : Pair) : Pt := ![u.1,u.2]
def pair (x : Pt) : Pair := (x 0,x 1)
@[simp] lemma vp (x : Pt) : vec (pair x) = x := by funext i; fin_cases i <;> rfl
@[simp] lemma pv (u : Pair) : pair (vec u) = u := rfl
def value (l : A) (u : Pair) := aeval (vec u) (poly l)
def U (l : A) (p : Code) := {u : Pair | value l u = 0 ∧ value p.1 u ≠ 0}
def action (p : Code) (u : Pair) : Pair :=
  (value p.2.1 u / value p.1 u,value p.2.2 u / value p.1 u)
def iso (l w : A) (p q : Code) :=
  (U l p).Nonempty ∧ (U w q).Nonempty ∧
  (∀ u ∈ U l p, action p u ∈ U w q ∧ action q (action p u) = u) ∧
  (∀ u ∈ U w q, action q u ∈ U l p ∧ action p (action q u) = u)
def absq (l : A) := Irreducible (MvPolynomial.map (Int.castRingHom K) (poly l))
def rq (l : A) := rat (poly l)
lemma baseInt (l : A) : base (rq l) = MvPolynomial.map (Int.castRingHom K) (poly l) := by
  unfold base rq rat
  rw [MvPolynomial.map_map]
  congr 1

lemma coded (p : M) : ∃ c : Code, (∀ l u, u ∈ U l c ↔ domain (rq l) p (vec u)) ∧
    ∀ u, action c u = pair (act p (vec u)) := by
  obtain ⟨c,h,e⟩ := pack p
  refine ⟨c,?_,?_⟩
  · intro l u
    rw [← h]
    simp [U,value,domain,rq,unpack,intEv]
  · intro u
    rw [← e]
    change (_,_) = (ev (rat (poly c.2.1)) (vec u) / ev (rat (poly c.1)) (vec u),
      ev (rat (poly c.2.2)) (vec u) / ev (rat (poly c.1)) (vec u))
    simp [intEv,value]

lemma target {g : Q} (ir : Irreducible (base g)) :
    ∃ w, absq w ∧ (poly w).totalDegree = g.totalDegree ∧
      (∃ a : ℚ, a ≠ 0 ∧ g = C a * rq w) ∧ ∀ y, ev (rq w) y = 0 ↔ ev g y = 0 := by
  obtain ⟨w,a,ha,e⟩ := intEq g
  change g = C a * rq w at e
  have nz : algebraMap ℚ K a ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr ha
  have unit : IsUnit (C (algebraMap ℚ K a) : PK) := IsUnit.map _ (isUnit_iff_ne_zero.mpr nz)
  refine ⟨w,?_,?_,⟨a,ha,e⟩,?_⟩
  · rw [absq,← baseInt]
    rw [e,base,map_mul,map_C,mul_comm,irreducible_mul_isUnit unit] at ir
    exact ir
  · have gn : g ≠ 0 := fun h => ir.ne_zero (by rw [h,base,map_zero])
    have wn : rq w ≠ 0 := fun h => gn (by rw [e,h,mul_zero])
    rw [e,totalDegree_mul_of_isDomain (by exact C_ne_zero.mpr ha) wn,totalDegree_C,zero_add]
    exact (degree (Int.castRingHom ℚ) (by intro x y; simp) (poly w)).symm
  · intro y
    simp [e,ev,ha]
end Charts
end
noncomputable section
namespace Charts
open MvPolynomial
theorem finish {T : Type} {l : A} {p : M} {x : T → Pt} {f : T → Pt}
    (onto : ∀ y, domain (rq l) p y → ∃ u, x u = y)
    (hf : ∀ u, act p (x u) = f u)
    (g : Q) (ir : Irreducible (base g))
    (res : ∃ q : M, Dense (rq l) g p ∧
      (∀ y, domain (rq l) p y → ev g (act p y) = 0) ∧
      (∀ y, domain (rq l) p y → ev q.1 (act p y) ≠ 0 → act q (act p y) = y) ∧
      (∃ y, domain (rq l) p y ∧ ev q.1 (act p y) ≠ 0)) :
    ∃ w a b, absq w ∧ (poly w).totalDegree = g.totalDegree ∧ iso l w a b ∧
      (∃ c : ℚ, c ≠ 0 ∧ g = C c * rq w) ∧
      (∃ u, pair (x u) ∈ U l a) ∧ ∀ u, pair (x u) ∈ U l a → action a (pair (x u)) = pair (f u) := by
  obtain ⟨w,hw,dw,sc,zw⟩ := target ir
  obtain ⟨q,den,fw,bk,wt⟩ := res
  obtain ⟨r,t,⟨y,hy⟩,⟨z,hz⟩,left,right,agree⟩ := sync den fw bk wt
  obtain ⟨a,ha,ea⟩ := coded r
  obtain ⟨b,hb,eb⟩ := coded t
  have hb' (u : Pair) : u ∈ U w b ↔ domain g t (vec u) := by
    rw [hb,domain,domain,zw]
  have ay : pair y ∈ U l a := by rw [ha,vp]; exact hy
  refine ⟨w,a,b,hw,dw,⟨⟨_,ay⟩,⟨pair z,by rw [hb',vp]; exact hz⟩,?_,?_⟩,sc,?_,?_⟩
  · intro u h
    obtain ⟨m,e⟩ := left _ ((ha _ _).mp h)
    rw [hb',eb,ea,vp,e,pv]
    exact ⟨m,rfl⟩
  · intro u h
    obtain ⟨m,e⟩ := right _ ((hb' _).mp h)
    rw [ha,ea,eb,vp,e,pv]
    exact ⟨m,rfl⟩
  · obtain ⟨u,hu⟩ := onto y (agree y hy).1
    exact ⟨u,by rw [hu]; exact ay⟩
  · intro u h
    rw [ha,vp] at h
    rw [ea,vp,(agree _ h).2,hf]

def source (l D : A) := {u : Pair | value l u = 0 ∧ value D u ≠ 0}
def sec {n : ℕ} (l D : A) (r : Fin n → A) (i : Fin n) (u : source l D) :=
  value (r i) u.val / value D u.val
def proj {n : ℕ} (D : A) (r : Fin n → A) (c : Fin 2 → Fin n → ℚ) : M :=
  (rq D,fun j => ∑ i, C (c j i) * rq (r i))
lemma projEv {n : ℕ} (l D : A) (r : Fin n → A) (c : Fin 2 → Fin n → ℚ)
    (u : source l D) (j : Fin 2) :
    act (proj D r c) (vec u.val) j = ∑ i, algebraMap ℚ K (c j i) * sec l D r i u := by
  simp only [act,proj,ev,map_sum,map_mul,aeval_C,Finset.sum_div,sec,value,mul_div_assoc]
  simp only [rq,rat,show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,aeval_map_algebraMap]
end Charts
end

-- Frozen statement and proof.
open Charts

theorem Conjectures.CenterManuscripts.ModelProjectionRecovery : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let K := AlgebraicClosure ℚ; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); ∀ l, absq l → let n := (poly l).totalDegree; let A := List (ℤ × ℕ × ℕ); ∀ (D : A) (r : Fin n → A), let V := {u : K × K | ev l u = 0 ∧ ev D u ≠ 0}; let s := fun (i : Fin n) (u : V) => ev (r i) u.val / ev D u.val; (V.Nonempty ∧ (∃ i : Fin n, ∀ u : V, s i u = 1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.2) ∧ ∀ k : ℕ, 1 ≤ k → Module.finrank K (Submodule.span K (Set.range (fun j : Fin k → Fin n => fun u : V => ∏ i : Fin k, s (j i) u))) = k * n) → let m := n + n; ∀ x : Fin m → ℚ, let f := fun u : V => let y := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.castAdd n i))) * s i u; let z := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.natAdd n i))) * s i u; ![y,z]; ∀ g : MvPolynomial (Fin 2) ℚ, g.totalDegree = n → (∀ u : V, MvPolynomial.aeval (f u) g = 0) → (∀ h : MvPolynomial (Fin 2) K, h.totalDegree < n → (∀ u : V, MvPolynomial.aeval (f u) h = 0) → h = 0) → ∃ w p q, absq w ∧ (poly w).totalDegree = n ∧ iso l w p q ∧ (∃ a : ℚ, a ≠ 0 ∧ g = MvPolynomial.C a * MvPolynomial.map (Int.castRingHom ℚ) (poly w)) ∧ (∃ u : V, u.val ∈ U l p) ∧ ∀ u : V, u.val ∈ U l p → act p u.val = (f u 0,f u 1)) := by
  classical
  intro poly₀ Z₀ abs₀ K₀ M₀ ev₀ U₀ act₀ iso₀ l hl n A D r V s h m x f g dg hg minimal
  obtain ⟨⟨v,hv⟩,⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,rank⟩ := h
  let u₀ : V := ⟨v,hv⟩
  let c : Fin 2 → Fin n → ℚ := ![fun t => x (Fin.castAdd n t),fun t => x (Fin.natAdd n t)]
  let p := proj D r c
  let y : V → Pt := fun u => vec u.val
  have hx (u : V) : domain (rq l) p (y u) := by
    change ev (rat (poly l)) _ = 0 ∧ ev (rat (poly D)) _ ≠ 0
    rw [intEv,intEv]
    exact u.property
  have onto (z : Pt) (hz : domain (rq l) p z) : ∃ u, y u = z := by
    change ev (rat (poly l)) z = 0 ∧ ev (rat (poly D)) z ≠ 0 at hz
    rw [intEv,intEv] at hz
    have hmem : pair z ∈ V := by
      change value l (pair z) = 0 ∧ value D (pair z) ≠ 0
      unfold value
      rw [vp]
      exact hz
    exact ⟨⟨pair z,hmem⟩,vp z⟩
  have hf (u : V) : act p (y u) = f u := by
    funext t
    change act (proj D r c) (vec u.val) t = _
    rw [projEv l D r c u t]
    fin_cases t <;> rfl
  have one : (1 : V → K) ∈ Recovery.space s 1 := by
    rw [show (1 : V → K) = s i from (funext hi).symm]
    exact Recovery.gen s i
  have src (t : Fin 2) : (fun u => y u t) ∈ Recovery.space s 1 := by
    fin_cases t
    · exact (show s j = fun u => y u 0 from funext hj) ▸ Recovery.gen s j
    · exact (show s k = fun u => y u 1 from funext hk) ▸ Recovery.gen s k
  have coords (t : Fin 2) : (fun u => f u t) ∈ Recovery.space s 1 := by
    have e : (fun u => f u t) = fun u => ∑ b, algebraMap ℚ K (c t b) * s b u := by
      funext u
      rw [← hf]
      exact projEv l D r c u t
    rw [e]
    exact Recovery.lin s _
  have ir : Irreducible (base (rq l)) := by rw [baseInt]; exact hl
  obtain ⟨irr,sol⟩ := project s ir u₀ hx onto hf (Fin.pos i) one coords src rank g dg hg minimal
  obtain ⟨w,a,b,hw,dw,iso',sc,wt,ag⟩ := finish onto hf g irr sol
  exact ⟨w,a,b,hw,dw.trans dg,iso',sc,wt,ag⟩
