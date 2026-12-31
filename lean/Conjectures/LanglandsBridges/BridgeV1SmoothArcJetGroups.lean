import Mathlib

theorem sj_eval {R S ι : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : ι → R)
    (f : MvPolynomial ι R) :
    MvPolynomial.eval (fun a => φ (A a)) (MvPolynomial.map φ f) = φ (MvPolynomial.eval A f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f b hf => simp only [map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval_X]

theorem sj_congr {R ι : Type} [CommRing R] (J : Ideal R) (A C : ι → R)
    (h : ∀ a, Ideal.Quotient.mk J (A a) = Ideal.Quotient.mk J (C a)) (f : MvPolynomial ι R)
    (hf : MvPolynomial.eval A f ∈ J) : MvPolynomial.eval C f ∈ J := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← sj_eval] at hf ⊢
  rw [← hf]
  congr 2
  funext a
  exact (h a).symm

theorem sj_step {O ι : Type} [CommRing O] (P : Set (MvPolynomial ι O)) (I : Ideal O) (N : ℕ)
    (hN : 1 ≤ N) (hS : Algebra.FormallySmooth O (MvPolynomial ι O ⧸ Ideal.span P)) (A : ι → O)
    (hA : ∀ f ∈ P, MvPolynomial.eval A f ∈ I ^ N) :
    ∃ A' : ι → O, (∀ f ∈ P, MvPolynomial.eval A' f ∈ I ^ (N+1)) ∧
      ∀ a, Ideal.Quotient.mk (I^N) (A' a) = Ideal.Quotient.mk (I^N) (A a) := by
  have aev : ∀ (J : Ideal O) (B : ι → O) (f : MvPolynomial ι O),
      MvPolynomial.aeval (fun a => Ideal.Quotient.mk J (B a)) f =
        Ideal.Quotient.mk J (MvPolynomial.eval B f) := by
    intro J B f
    rw [← sj_eval, MvPolynomial.eval_map, MvPolynomial.aeval_def]
    rfl
  let g0 : MvPolynomial ι O →ₐ[O] O ⧸ I^N := MvPolynomial.aeval (fun a => Ideal.Quotient.mk (I^N) (A a))
  have hg0 : ∀ f ∈ Ideal.span P, g0 f = 0 := by
    intro f hf
    have : Ideal.span P ≤ RingHom.ker g0 := Ideal.span_le.2 fun f hf => by
      show g0 f = 0
      exact (aev _ A f).trans (Ideal.Quotient.eq_zero_iff_mem.2 (hA f hf))
    exact this hf
  let g : (MvPolynomial ι O ⧸ Ideal.span P) →ₐ[O] O ⧸ I^N := Ideal.Quotient.liftₐ _ g0 hg0
  have hle : I^(N+1) ≤ I^N := Ideal.pow_le_pow_right (Nat.le_succ N)
  let q : (O ⧸ I^(N+1)) →ₐ[O] O ⧸ I^N := Ideal.Quotient.factorₐ O hle
  have hqm : ∀ x, q (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := fun x => rfl
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  have hnil : IsNilpotent (RingHom.ker q) := by
    refine ⟨2, ?_⟩
    have h1 : RingHom.ker q ≤ (I^N).map (Ideal.Quotient.mk (I^(N+1))) := by
      intro y hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have : q (Ideal.Quotient.mk _ x) = 0 := hy
      rw [hqm, Ideal.Quotient.eq_zero_iff_mem] at this
      exact Ideal.mem_map_of_mem _ this
    have h2 : (RingHom.ker q)^2 ≤ ⊥ := by
      refine (Ideal.pow_right_mono h1 2).trans ?_
      rw [← Ideal.map_pow, ← pow_mul, Ideal.map_le_iff_le_comap]
      intro x hx
      show Ideal.Quotient.mk _ x = 0
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_le_pow_right (by omega) hx)
    exact le_bot_iff.1 h2
  let h := Algebra.FormallySmooth.liftOfSurjective g q hq hnil
  have hh : ∀ x, q (h x) = g x := Algebra.FormallySmooth.liftOfSurjective_apply g q hq hnil
  choose A' hA' using fun a => Ideal.Quotient.mk_surjective (h (Ideal.Quotient.mk _ (MvPolynomial.X a)))
  have hcomp : ∀ f, h (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (MvPolynomial.eval A' f) := by
    intro f
    rw [← aev]
    have : h.comp (Ideal.Quotient.mkₐ O (Ideal.span P)) =
        MvPolynomial.aeval (fun a => Ideal.Quotient.mk (I^(N+1)) (A' a)) := by
      apply MvPolynomial.algHom_ext
      intro a
      rw [MvPolynomial.aeval_X, hA']
      rfl
    exact DFunLike.congr_fun this f
  refine ⟨A', fun f hf => ?_, fun a => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← hcomp,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hf), map_zero]
  · rw [← hqm, hA', hh]
    show g0 (MvPolynomial.X a) = _
    exact MvPolynomial.aeval_X _ a

theorem sj_mk {k : Type} [Field k] (N : ℕ) (u v : PowerSeries k) :
    Ideal.Quotient.mk ((Ideal.span {PowerSeries.X} : Ideal (PowerSeries k))^N) u =
      Ideal.Quotient.mk _ v ↔ ∀ m < N, PowerSeries.coeff m u = PowerSeries.coeff m v := by
  rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

theorem sj_limit {k ι : Type} [Field k] (N : ℕ) (hN : 1 ≤ N) (B : ℕ → ι → PowerSeries k)
    (h : ∀ j a m, m < N + j → PowerSeries.coeff m (B (j+1) a) = PowerSeries.coeff m (B j a)) :
    ∃ C : ι → PowerSeries k, ∀ j a m, m < N + j →
      PowerSeries.coeff m (C a) = PowerSeries.coeff m (B j a) := by
  have hst : ∀ j a m, m < N + j → ∀ l, j ≤ l →
      PowerSeries.coeff m (B l a) = PowerSeries.coeff m (B j a) := by
    intro j a m hm l hl
    induction l, hl using Nat.le_induction with
    | base => rfl
    | succ l hl ih => rw [h l a m (by omega), ih]
  refine ⟨fun a => PowerSeries.mk fun m => PowerSeries.coeff m (B m a), fun j a m hm => ?_⟩
  rw [PowerSeries.coeff_mk]
  rcases le_total j m with hjm | hjm
  · exact hst j a m hm m hjm
  · exact (hst m a m (by omega) j hjm).symm

theorem sj_zero {k : Type} [Field k] (u : PowerSeries k)
    (h : ∀ N, u ∈ (Ideal.span {PowerSeries.X} : Ideal (PowerSeries k))^N) : u = 0 := by
  ext m
  have h1 := h (m+1)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at h1
  rw [h1 m (Nat.lt_succ_self m), map_zero]

theorem sj_lift {k ι : Type} [Field k] (P : Set (MvPolynomial ι (PowerSeries k))) (N : ℕ)
    (hN : 1 ≤ N)
    (hS : Algebra.FormallySmooth (PowerSeries k) (MvPolynomial ι (PowerSeries k) ⧸ Ideal.span P))
    (A : ι → PowerSeries k)
    (hA : ∀ f ∈ P, MvPolynomial.eval A f ∈
      (Ideal.span {PowerSeries.X} : Ideal (PowerSeries k)) ^ N) :
    ∃ C : ι → PowerSeries k, (∀ f ∈ P, MvPolynomial.eval C f = 0) ∧
      ∀ a, ∀ m < N, PowerSeries.coeff m (C a) = PowerSeries.coeff m (A a) := by
  have hstep : ∀ (M : ℕ) (A : ι → PowerSeries k), ∃ A' : ι → PowerSeries k, 1 ≤ M →
      (∀ f ∈ P, MvPolynomial.eval A f ∈
        (Ideal.span {PowerSeries.X} : Ideal (PowerSeries k)) ^ M) →
      (∀ f ∈ P, MvPolynomial.eval A' f ∈
        (Ideal.span {PowerSeries.X} : Ideal (PowerSeries k)) ^ (M+1)) ∧
      ∀ a, ∀ m < M, PowerSeries.coeff m (A' a) = PowerSeries.coeff m (A a) := by
    intro M A
    by_cases h : 1 ≤ M ∧ ∀ f ∈ P, MvPolynomial.eval A f ∈
        (Ideal.span {PowerSeries.X} : Ideal (PowerSeries k)) ^ M
    · obtain ⟨A', h1, h2⟩ := sj_step P _ M h.1 hS A h.2
      exact ⟨A', fun _ _ => ⟨h1, fun a => (sj_mk M _ _).1 (h2 a)⟩⟩
    · exact ⟨A, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose nx hnx using hstep
  let B : ℕ → ι → PowerSeries k := fun j => Nat.rec A (fun j B => nx (N+j) B) j
  have hB : ∀ j, ∀ f ∈ P, MvPolynomial.eval (B j) f ∈
      (Ideal.span {PowerSeries.X} : Ideal (PowerSeries k)) ^ (N+j) := by
    intro j
    induction j with
    | zero => exact hA
    | succ j ih => exact (hnx (N+j) (B j) (by omega) ih).1
  obtain ⟨C, hC⟩ := sj_limit N hN B
    (fun j a m hm => (hnx (N+j) (B j) (by omega) (hB j)).2 a m hm)
  refine ⟨C, fun f hf => sj_zero _ fun M => ?_, fun a m hm => hC 0 a m hm⟩
  exact Ideal.pow_le_pow_right (by omega : M ≤ N+M) (sj_congr _ (B M) C
    (fun a => (sj_mk _ _ _).2 fun m hm => (hC M a m hm).symm) f (hB M f hf))

theorem Conjectures.LanglandsBridges.BridgeV1SmoothArcJetGroups : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [Group K] (m : ℕ)
      (P : Set (MvPolynomial (Fin m × Fin m) (PowerSeries k)))
      (b : K →* Matrix (Fin m) (Fin m) (PowerSeries k)) (s : K →* K) (σ : k →+* k),
    let O := PowerSeries k
    let I := (Ideal.span {PowerSeries.X} : Ideal O)
    let R := fun n : ℕ => O ⧸ I^(n+1)
    let t := fun n : ℕ => Ideal.Quotient.mk (I^(n+1))
    Algebra.FormallySmooth O (MvPolynomial (Fin m × Fin m) O ⧸ Ideal.span P) →
    Function.Injective b →
    (∀ A : Matrix (Fin m) (Fin m) O,
      (∀ f ∈ P, MvPolynomial.eval (fun a : Fin m × Fin m => A a.1 a.2) f = 0) ↔ ∃ x, b x = A) →
    (∀ x i j, b (s x) i j = PowerSeries.map σ (b x i j)) →
    ∃ (G : ℕ → Type) (_ : ∀ n, Group (G n))
      (r : ∀ n, K →* G n) (p : ∀ n, G (n+1) →* G n) (φ : ∀ n, G n →* G n)
      (ρ : ∀ n, G n →* Matrix (Fin m) (Fin m) (R n)),
      (∀ n, Function.Injective (ρ n)) ∧
      (∀ n x i j, ρ n (r n x) i j = t n (b x i j)) ∧
      (∀ n (A : Matrix (Fin m) (Fin m) (R n)),
        (∀ f ∈ P, MvPolynomial.eval (fun a : Fin m × Fin m => A a.1 a.2)
          (MvPolynomial.map (t n) f) = 0) ↔ ∃ x, ρ n x = A) ∧
      (∀ n, Function.Surjective (r n)) ∧
      (∀ n, Function.Surjective (p n)) ∧
      (∀ n x, p n (r (n+1) x) = r n x) ∧
      (∀ n x, φ n (r n x) = r n (s x)) ∧
      (∀ n x, p n (φ (n+1) x) = φ n (p n x)) ∧
      ∀ x : ∀ n, G n, (∀ n, p n (x (n+1)) = x n) → ∃! a : K, ∀ n, r n a = x n) := by
  classical
  intro k K _ _ m P b s σ O I R t hS hb hP hs
  have tk : ∀ n (u v : O), t n u = t n v ↔
      ∀ l < n+1, PowerSeries.coeff l u = PowerSeries.coeff l v := fun n u v => sj_mk (n+1) u v
  let β : ∀ n, K →* Matrix (Fin m) (Fin m) (R n) := fun n =>
    ((t n).mapMatrix : Matrix (Fin m) (Fin m) O →+* Matrix (Fin m) (Fin m) (R n)).toMonoidHom.comp b
  have hβ : ∀ n x i j, β n x i j = t n (b x i j) := fun n x i j => rfl
  have βk : ∀ n x y, β n x = β n y ↔
      ∀ i j, ∀ l < n+1, PowerSeries.coeff l (b x i j) = PowerSeries.coeff l (b y i j) := by
    intro n x y
    constructor
    · intro h i j
      exact (tk n _ _).1 (congrFun (congrFun h i) j)
    · intro h
      ext i j
      exact (tk n _ _).2 (h i j)
  have hle : ∀ n, (β (n+1)).ker ≤ (β n).ker.comap (MonoidHom.id K) := by
    intro n x hx
    show β n x = 1
    have h1 : β (n+1) x = β (n+1) 1 := (MonoidHom.mem_ker.1 hx).trans (map_one _).symm
    rw [← map_one (β n), βk]
    exact fun i j l hl => (βk _ _ _).1 h1 i j l (by omega)
  have hsle : ∀ n, (β n).ker ≤ (β n).ker.comap s := by
    intro n x hx
    show β n (s x) = 1
    have h1 : β n x = β n 1 := (MonoidHom.mem_ker.1 hx).trans (map_one _).symm
    rw [← map_one (β n), ← map_one s, βk]
    intro i j l hl
    rw [hs, hs, PowerSeries.coeff_map, PowerSeries.coeff_map, (βk _ _ _).1 h1 i j l hl]
  let ρ : ∀ n, (K ⧸ (β n).ker) →* Matrix (Fin m) (Fin m) (R n) := fun n =>
    QuotientGroup.lift (β n).ker (β n) le_rfl
  have hρr : ∀ n x, ρ n (QuotientGroup.mk' (β n).ker x) = β n x := fun n x => rfl
  have hρi : ∀ n, Function.Injective (ρ n) := by
    intro n x y h
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ y
    rw [hρr, hρr] at h
    refine QuotientGroup.eq.2 (MonoidHom.mem_ker.2 ?_)
    rw [map_mul, ← h, ← map_mul, inv_mul_cancel, map_one]
  have hrk : ∀ n x y, QuotientGroup.mk' (β n).ker x = QuotientGroup.mk' (β n).ker y ↔
      ∀ i j, ∀ l < n+1, PowerSeries.coeff l (b x i j) = PowerSeries.coeff l (b y i j) := by
    intro n x y
    rw [← βk, ← hρr, ← hρr, (hρi n).eq_iff]
  refine ⟨fun n => K ⧸ (β n).ker, fun n => inferInstance, fun n => QuotientGroup.mk' (β n).ker,
    fun n => QuotientGroup.map _ _ (MonoidHom.id K) (hle n),
    fun n => QuotientGroup.map _ _ s (hsle n), ρ, hρi, fun n x i j => rfl, ?_,
    fun n => QuotientGroup.mk'_surjective _, ?_, fun n x => rfl, fun n x => rfl, ?_, ?_⟩
  · intro n A
    constructor
    · intro hA
      choose A0 hA0 using fun a : Fin m × Fin m => Ideal.Quotient.mk_surjective (A a.1 a.2)
      have h1 : ∀ f ∈ P, MvPolynomial.eval A0 f ∈
          (Ideal.span {PowerSeries.X} : Ideal (PowerSeries k)) ^ (n+1) := by
        intro f hf
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← sj_eval]
        refine Eq.trans ?_ (hA f hf)
        congr 2
        funext a
        exact hA0 a
      obtain ⟨C, hC0, hC⟩ := sj_lift P (n+1) (by omega) hS A0 h1
      obtain ⟨x, hx⟩ := (hP (Matrix.of fun i j => C (i,j))).1 hC0
      refine ⟨QuotientGroup.mk' _ x, ?_⟩
      ext i j
      rw [hρr, hβ, hx]
      exact ((tk n _ _).2 (hC (i,j))).trans (hA0 (i,j))
    · rintro ⟨x, rfl⟩ f hf
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
      refine (sj_eval (t n) (fun a : Fin m × Fin m => b x a.1 a.2) f).trans ?_
      rw [(hP (b x)).2 ⟨x, rfl⟩ f hf, map_zero]
  · intro n y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ y
    exact ⟨QuotientGroup.mk' _ x, rfl⟩
  · intro n x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
    rfl
  · intro x hx
    choose a ha using fun n => QuotientGroup.mk'_surjective (β n).ker (x n)
    have hc : ∀ n, QuotientGroup.mk' (β n).ker (a (n+1)) = QuotientGroup.mk' (β n).ker (a n) := by
      intro n
      rw [ha n, ← hx n, ← ha (n+1)]
      rfl
    obtain ⟨C, hC⟩ := sj_limit 1 le_rfl (fun j (e : Fin m × Fin m) => b (a j) e.1 e.2)
      (fun j e l hl => (hrk j _ _).1 (hc j) e.1 e.2 l (by omega))
    have hC0 : ∀ f ∈ P, MvPolynomial.eval C f = 0 := by
      intro f hf
      refine sj_zero _ fun M => ?_
      refine Ideal.pow_le_pow_right (by omega : M ≤ 1+M) (sj_congr _
        (fun e : Fin m × Fin m => b (a M) e.1 e.2) C
        (fun e => (sj_mk _ _ _).2 fun l hl => (hC M e l hl).symm) f ?_)
      rw [(hP (b (a M))).2 ⟨_, rfl⟩ f hf]
      exact Ideal.zero_mem _
    obtain ⟨c, hcb⟩ := (hP (Matrix.of fun i j => C (i,j))).1 hC0
    refine ⟨c, fun n => ?_, fun c' hc' => ?_⟩
    · show QuotientGroup.mk' (β n).ker c = x n
      rw [← ha n, hrk]
      intro i j l hl
      rw [hcb]
      exact hC n (i,j) l (by omega)
    · apply hb
      rw [hcb]
      ext i j l
      have h1 : QuotientGroup.mk' (β l).ker c' = QuotientGroup.mk' (β l).ker (a l) :=
        (hc' l).trans (ha l).symm
      exact ((hrk l _ _).1 h1 i j l (by omega)).trans (hC l (i,j) l (by omega)).symm
