import Conjectures.LanglandsBridges.Assembly.Core.Jordan
noncomputable section
namespace LiuJordan
set_option maxHeartbeats 3200000
set_option Elab.async false

/-- Paired power identities specialize to the semisimple parts. Exponential
polynomial argument adapted from the verified BridgeCyclicJordanEnvelope.
No realization of a joint algebraic subgroup is used. -/
theorem paired (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {m n : ℕ}
    (s u : (Matrix (Fin m) (Fin m) k)ˣ) (t a v : (Matrix (Fin n) (Fin n) k)ˣ)
    (cs : Commute s u) (hs : Module.End.IsSemisimple s.val.toLin') (hu : IsNilpotent (u.val - 1))
    (ht : Module.End.IsSemisimple t.val.toLin')
    (ca : Commute a v) (ha : Module.End.IsSemisimple a.val.toLin') (hv : IsNilpotent (v.val - 1))
    (P : Fin n → Fin n → MvPolynomial (Bool × Fin m × Fin m) k) :
    let ev := fun {d : ℕ} (h : (Matrix (Fin d) (Fin d) k)ˣ)
        (Q : MvPolynomial (Bool × Fin d × Fin d) k) =>
          MvPolynomial.eval (fun z => (if z.1 then h else h⁻¹).val z.2.1 z.2.2) Q
    (∀ r : ℕ, ∀ i j, ((a*v)^r).val i j =
      ∑ l, ev ((s*u)^r) (P i l) * (t^r).val l j) →
    ∀ i j, a.val i j = ∑ l, ev s (P i l) * t.val l j := by
  classical
  intro ev h i j
  let E : ℤ → ℤ → (MonoidAlgebra (Polynomial k) kˣ →+* k) := fun a b =>
    MonoidAlgebra.liftNCRingHom (Polynomial.evalRingHom (b : k))
      ((Units.coeHom k).comp (zpowGroupHom a)) (fun _ _ => Commute.all _ _)
  have hE1 : ∀ a b χ p, E a b (MonoidAlgebra.single χ p) = p.eval (b : k) * ((χ ^ a : kˣ) : k) := by
    intro a b χ p
    simp [E]
  have hEs : ∀ a b c, E a b c = ∑ χ ∈ c.coeff.support, (c.coeff χ).eval (b : k) * ((χ ^ a : kˣ) : k) := by
    intro a b c
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single c]
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun χ _ => hE1 a b χ _
  -- independence of exponential polynomials
  have key : ∀ c, (∀ r : ℕ, E r r c = 0) → c = 0 := by
    intro c hc
    let T : Module.End k (ℕ → k) :=
      { toFun := fun f r => f (r + 1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hT : ∀ (χ : k) (m : ℕ) (h : k → k), ((T - χ • (1 : Module.End k (ℕ → k))) ^ m)
        (fun r : ℕ => χ ^ r * h r) = fun r : ℕ => χ ^ (r + m) * ((fwdDiff (1 : k))^[m] h) r := by
      intro χ m
      induction m with
      | zero => intro h; simp
      | succ m ih =>
        intro h
        rw [pow_succ, mul_apply_eq_comp]
        have h1 : (T - χ • (1 : Module.End k (ℕ → k))) (fun r : ℕ => χ ^ r * h r)
            = χ • (fun r : ℕ => χ ^ r * (fwdDiff (1 : k) h) r) := by
          funext r
          simp [T, fwdDiff]
          ring
        rw [h1, map_smul, ih]
        funext r
        simp only [Pi.smul_apply, smul_eq_mul, Function.iterate_succ, Function.comp]
        ring
    have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
      ((T.independent_genEigenspace ⊤).comp (Units.val_injective (α := k)))
      c.coeff.support (fun χ => fun r : ℕ => (χ : k) ^ r * (c.coeff χ).eval (r : k)) (by
        intro χ _
        refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨(c.coeff χ).natDegree + 1, ?_⟩
        rw [hT (χ : k) _ (fun x => (c.coeff χ).eval x)]
        rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_self _)]
        funext r
        simp) (by
        funext r
        have := hc r
        rw [hEs] at this
        simpa [mul_comm] using this)
    have hz : c.coeff = 0 := by
      ext1 χ
      by_cases hχ : χ ∈ c.coeff.support
      · have h2 := hind χ hχ
        refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
        refine (Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono ?_
        rintro _ ⟨r, rfl⟩
        have h3 := congrFun h2 r
        simpa using h3
      · simpa using hχ
    exact MonoidAlgebra.coeff_eq_zero.1 hz
  let good : (ℤ → ℤ → k) → Prop := fun F => ∃ c, ∀ a b, E a b c = F a b
  have gadd : ∀ F G, good F → good G → good (fun a b => F a b + G a b) := by
    rintro F G ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, fun a b => by rw [map_add, hc, hd]⟩
  have gmul : ∀ F G, good F → good G → good (fun a b => F a b * G a b) := by
    rintro F G ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, fun a b => by rw [map_mul, hc, hd]⟩
  have gconst : ∀ x : k, good (fun _ _ => x) := fun x =>
    ⟨MonoidAlgebra.single 1 (Polynomial.C x), fun a b => by rw [hE1]; simp⟩
  have gsum : ∀ {ι : Type} (t : Finset ι) (F : ι → ℤ → ℤ → k), (∀ i ∈ t, good (F i)) →
      good (fun a b => ∑ i ∈ t, F i a b) := by
    intro ι t F h
    choose! c hc using h
    exact ⟨∑ i ∈ t, c i, fun a b => by
      rw [map_sum]; exact Finset.sum_congr rfl fun i hi => hc i hi a b⟩
  -- semisimple part
  have gss : ∀ {n : ℕ}, ∀ s : (Matrix (Fin n) (Fin n) k)ˣ, Module.End.IsSemisimple s.val.toLin' →
      ∀ (e : ℤ) i j, good (fun a _ => (s ^ (e * a)).val i j) := by
    intro n s hs e i j
    have hv : ∀ v : Fin n → k, ∀ i, good (fun a _ => ((s ^ (e * a)).val.mulVec v) i) := by
      intro v
      have hvt : v ∈ ⨆ μ, Module.End.eigenspace s.val.toLin' μ := by
        rw [hs.iSup_eigenspace_eq_top]; trivial
      refine Submodule.iSup_induction _ (motive := fun v => ∀ i, good (fun a _ => ((s ^ (e * a)).val.mulVec v) i)) hvt ?_ ?_ ?_
      · intro μ w hw i
        have hw1 : s.val.mulVec w = μ • w := by
          simpa using Module.End.mem_eigenspace_iff.1 hw
        by_cases hw0 : w = 0
        · subst hw0
          simpa using gconst 0
        have hμ : μ ≠ 0 := by
          rintro rfl
          apply hw0
          have : (s⁻¹).val.mulVec (s.val.mulVec w) = 0 := by rw [hw1]; simp
          rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec] at this
        let m : kˣ := Units.mk0 μ hμ
        have hw2 : (s⁻¹).val.mulVec w = (m⁻¹ : kˣ).val • w := by
          have h1 : w = m⁻¹.val • s.val.mulVec w := by
            rw [hw1, smul_smul]
            simp [m, hμ]
          conv_lhs => rw [h1]
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, Matrix.one_mulVec]
        have hz : ∀ z : ℤ, (s ^ z).val.mulVec w = (m ^ z : kˣ).val • w := by
          intro z
          induction z using Int.induction_on with
          | zero => simp
          | succ i ih =>
            rw [zpow_add_one, zpow_add_one, Units.val_mul, ← Matrix.mulVec_mulVec, hw1,
              Matrix.mulVec_smul, ih, smul_smul, Units.val_mul, mul_comm]
            rfl
          | pred i ih =>
            rw [zpow_sub_one, zpow_sub_one, Units.val_mul, ← Matrix.mulVec_mulVec, hw2,
              Matrix.mulVec_smul, ih, smul_smul, Units.val_mul, mul_comm]
        refine ⟨MonoidAlgebra.single (m ^ e) (Polynomial.C (w i)), fun a b => ?_⟩
        beta_reduce
        rw [hE1, hz, zpow_mul, Polynomial.eval_C, Pi.smul_apply, smul_eq_mul, mul_comm]
      · intro i
        simpa using gconst 0
      · intro x y hx hy i
        have := gadd _ _ (hx i) (hy i)
        simpa [Matrix.mulVec_add] using this
    have := hv (Pi.single j 1) i
    simpa using this
  -- unipotent part
  have gun : ∀ {n : ℕ}, ∀ u : (Matrix (Fin n) (Fin n) k)ˣ, IsNilpotent (u.val - 1) →
      ∀ (e : ℤ) i j, good (fun _ b => (u ^ (e * b)).val i j) := by
    intro n u hu e i j
    obtain ⟨m, hm⟩ := hu
    set N := u.val - 1 with hN
    have huN : u.val = 1 + N := by rw [hN]; abel
    let W : ℤ → Matrix (Fin n) (Fin n) k := fun z =>
      ∑ i ∈ Finset.range (m + 1), ((Ring.choose z i : ℤ) : k) • N ^ i
    have hW0 : W 0 = 1 := by
      simp only [W]
      rw [Finset.sum_range_succ']
      simp [Ring.choose_zero_succ]
    have hW1 : ∀ z, W (z + 1) = u.val * W z := by
      intro z
      have h1 : W (z + 1) = (∑ i ∈ Finset.range m, ((Ring.choose z i : ℤ) : k) • N ^ (i + 1))
          + W z := by
        simp only [W]
        rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i => ((Ring.choose z i : ℤ) : k) • N ^ i),
          ← add_assoc, ← Finset.sum_add_distrib]
        simp only [Ring.choose_succ_succ, Ring.choose_zero_right, Int.cast_add, add_smul]
      have h2 : N * W z = ∑ i ∈ Finset.range m, ((Ring.choose z i : ℤ) : k) • N ^ (i + 1) := by
        simp only [W]
        rw [Finset.sum_range_succ, hm, smul_zero, mul_add, mul_zero, Finset.mul_sum]
        simp [pow_succ']
      rw [h1, huN, add_mul, one_mul, h2, add_comm]
    have hWz : ∀ z : ℤ, (u ^ z).val = W z := by
      intro z
      induction z using Int.induction_on with
      | zero => simp [hW0]
      | succ i ih => rw [hW1, ← ih, add_comm, zpow_add, zpow_one, Units.val_mul]
      | pred i ih =>
        have h1 := hW1 (-(i : ℤ) - 1)
        rw [sub_add_cancel, ← ih] at h1
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Units.val_mul, h1, ← mul_assoc,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, ← sub_eq_neg_add]
    have hch : ∀ (z : ℤ) (i : ℕ), ((Ring.choose z i : ℤ) : k)
        = (descPochhammer k i).eval (z : k) * ((i.factorial : k))⁻¹ := by
      intro z i
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose z i
      rw [← Polynomial.eval_eq_smeval] at h1
      rw [← descPochhammer_eval_cast, h1]
      have : (i.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
      push_cast [nsmul_eq_mul]
      field_simp
    have : (fun _ b => (u ^ (e * b)).val i j : ℤ → ℤ → k) = fun _ b =>
        ∑ l ∈ Finset.range (m + 1), ((Ring.choose (e * b) l : ℤ) : k) * (N ^ l) i j := by
      funext _ b
      rw [hWz]
      simp [W, Matrix.sum_apply]
    rw [this]
    refine gsum _ (fun l _ b => ((Ring.choose (e * b) l : ℤ) : k) * (N ^ l) i j) fun l _ =>
      gmul _ _ ?_ (gconst _)
    refine ⟨MonoidAlgebra.single 1 (((descPochhammer k l).comp
      (Polynomial.C (e : k) * Polynomial.X)) * Polynomial.C ((l.factorial : k))⁻¹), fun a b => ?_⟩
    beta_reduce
    rw [hE1, hch]
    simp [Polynomial.eval_comp]

  have ge : ∀ {n : ℕ} (s u : (Matrix (Fin n) (Fin n) k)ˣ),
      Module.End.IsSemisimple s.val.toLin' → IsNilpotent (u.val - 1) →
      ∀ P : MvPolynomial (Bool × Fin n × Fin n) k, good (fun a b => ev (s^a*u^b) P) := by
    intro n s u hssM hun P
    have hent : ∀ x : Bool × Fin n × Fin n, good (fun a b =>
        (if x.1 then (s ^ a * u ^ b) else (s ^ a * u ^ b)⁻¹).val x.2.1 x.2.2) := by
      rintro ⟨x, i, j⟩
      cases x
      · have := gsum Finset.univ (fun l a b => (u ^ (-1 * b)).val i l * (s ^ (-1 * a)).val l j)
          fun l _ => gmul _ _ (gun u hun (-1) i l) (gss s hssM (-1) l j)
        simpa [mul_inv_rev, Matrix.mul_apply] using this
      · have := gsum Finset.univ (fun l a b => (s ^ (1 * a)).val i l * (u ^ (1 * b)).val l j)
          fun l _ => gmul _ _ (gss s hssM 1 i l) (gun u hun 1 l j)
        simpa [Matrix.mul_apply] using this
    have hgood : good (fun a b => ev (s ^ a * u ^ b) P) := by

      induction P using MvPolynomial.induction_on with
      | C x => simpa [ev] using gconst x
      | add p q hp hq => simpa [ev] using gadd _ _ hp hq
      | mul_X p x hp => simpa [ev] using gmul _ _ hp (hent x)

    exact hgood
  have lhs : good (fun x y => (a^x*v^y).val i j) := by
    simpa [ev] using ge a v ha hv (MvPolynomial.X (true,i,j))
  have rhs : good (fun x y => ∑ l, ev (s^x*u^y) (P i l) * (t^x).val l j) := by
    refine gsum _ (fun l x y => ev (s^x*u^y) (P i l) * (t^x).val l j) ?_
    intro l _
    exact gmul _ _ (ge s u hs hu _) (by simpa using gss t ht 1 l j)
  obtain ⟨p,hp⟩ := lhs
  obtain ⟨q,hq⟩ := rhs
  have eq : p = q := by
    apply sub_eq_zero.mp
    apply key
    intro r
    rw [map_sub,hp,hq,sub_eq_zero]
    simpa only [ca.mul_pow,cs.mul_pow,zpow_natCast] using h r i j
  subst q
  simpa using (hp 1 0).symm.trans (hq 1 0)
end LiuJordan
#print axioms LiuJordan.paired
