/- Adapted from Conjectures.LanglandsBridges.V4SuInertPrincipalSphericalSums by congge114, goldbach-proofs fe35bc50a4e1 (Apache-2.0).
   Renamed declarations for simultaneous SL and SU imports. -/
import Mathlib
import Conjectures.LanglandsBridges.Assembly.Compat.V4SuInertIntegralIwasawaDescent

namespace V4SuCompatSph4

theorem scalar {E : Type} [Field E] (O : ValuationSubring E) (ϖ : Eˣ)
    (hp : ∀ a : ℤ, ((ϖ ^ a : Eˣ) : E) ∈ O ↔ 0 ≤ a)
    (hx : ∀ x : Eˣ, ∃ a : ℤ, ((x * ϖ ^ (-a) : Eˣ) : E) ∈ O ∧
      (((x * ϖ ^ (-a))⁻¹ : Eˣ) : E) ∈ O)
    (hr : ∃ R : Finset E, ∀ y ∈ O, ∃ r ∈ R, r ∈ O ∧ (y-r)/ϖ.val ∈ O)
    (S : Finset E) :
    ∃ (c : E) (I : Type) (_ : Fintype I) (code : E → I), c ≠ 0 ∧
      (∀ y ∈ S, c*y ∈ O) ∧
      (∀ a b : E, a ∈ O → b ∈ O → code a = code b → (a-b)/(c*c) ∈ O) := by
  classical
  have hπ : ϖ.val ∈ O := by simpa using (hp 1).mpr (by decide)
  have clearOne (y : E) : ∃ n : ℕ, ϖ.val ^ n * y ∈ O := by
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy]⟩
    let x := Units.mk0 y hy
    obtain ⟨a, ha, _⟩ := hx x
    let j := (-a).toNat
    have hj : 0 ≤ a + (j : ℤ) := by unfold j; omega
    have hm := O.toSubring.mul_mem ha ((hp _).mpr hj)
    rw [← Units.val_mul, mul_assoc, ← zpow_add,
      show -a + (a + (j : ℤ)) = (j : ℤ) by ring, zpow_natCast] at hm
    exact ⟨j, by simpa [x, mul_comm] using hm⟩
  have clearAll (T : Finset E) : ∃ n : ℕ, ∀ y ∈ T, ϖ.val ^ n * y ∈ O := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert y T _ ih =>
      obtain ⟨j, hj⟩ := clearOne y
      obtain ⟨n, hn⟩ := ih
      refine ⟨n+j, ?_⟩
      intro z hz
      rw [pow_add]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [mul_assoc]
        exact O.toSubring.mul_mem (O.pow_mem hπ _) hj
      · rw [mul_comm (ϖ.val ^ n), mul_assoc]
        exact O.toSubring.mul_mem (O.pow_mem hπ _) (hn z hz)
  obtain ⟨R, hR⟩ := hr
  obtain ⟨r₀, hr₀, _, _⟩ := hR 0 O.zero_mem
  have pick (a : E) : ∃ r : ↥R, a ∈ O → (a - r.val) / ϖ.val ∈ O := by
    by_cases ha : a ∈ O
    · obtain ⟨r, hr', _, h⟩ := hR a ha
      exact ⟨⟨r, hr'⟩, fun _ => h⟩
    · exact ⟨⟨r₀, hr₀⟩, fun h => (ha h).elim⟩
  let rep := fun a => (pick a).choose
  let digitTail := fun a => (a - (rep a).val) / ϖ.val
  have hnxt (a : E) (ha : a ∈ O) : digitTail a ∈ O := (pick a).choose_spec ha
  have codePow (n : ℕ) : ∃ (I : Type) (_ : Fintype I) (code : E → I),
      ∀ a b : E, a ∈ O → b ∈ O → code a = code b → (a-b)/ϖ.val^n ∈ O := by
    induction n with
    | zero =>
      refine ⟨Unit, inferInstance, fun _ => (), ?_⟩
      intro a b ha hb _
      simpa using O.sub_mem ha hb
    | succ n ih =>
      obtain ⟨I, hI, code, hc⟩ := ih
      refine ⟨↥R × I, inferInstance, fun a => (rep a, code (digitTail a)), ?_⟩
      intro a b ha hb he
      obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
      have hm := hc _ _ (hnxt a ha) (hnxt b hb) he₂
      have heq : (digitTail a - digitTail b) / ϖ.val^n = (a-b)/ϖ.val^(n+1) := by
        unfold digitTail
        rw [he₁, ← sub_div, sub_sub_sub_cancel_right, div_div, pow_succ']
      rwa [heq] at hm
  obtain ⟨n, hn⟩ := clearAll S
  obtain ⟨I, hI, code, hc⟩ := codePow (n+n)
  refine ⟨ϖ.val ^ n, I, hI, code, pow_ne_zero _ ϖ.ne_zero, hn, ?_⟩
  simpa only [pow_add] using hc

end V4SuCompatSph4

namespace V4SuCompatSph4

open V4SuCompatTW V4SuCompatInert

theorem codes {E : Type} [Field E] {n : ℕ} (O : ValuationSubring E) (ϖ : Eˣ)
    (hp : ∀ a : ℤ, ((ϖ ^ a : Eˣ) : E) ∈ O ↔ 0 ≤ a)
    (hx : ∀ x : Eˣ, ∃ a : ℤ, ((x * ϖ ^ (-a) : Eˣ) : E) ∈ O ∧
      (((x * ϖ ^ (-a))⁻¹ : Eˣ) : E) ∈ O)
    (hr : ∃ R : Finset E, ∀ y ∈ O, ∃ r ∈ R, r ∈ O ∧ (y-r)/ϖ.val ∈ O)
    (d : V4SuCompatTW.G E n) :
    ∃ (I : Type) (_ : Fintype I) (code : V4SuCompatTW.G E n → I),
      ∀ a b, V4SuCompatTW.K O a → V4SuCompatTW.K O b → code a = code b → V4SuCompatTW.K O ((a*d)⁻¹*(b*d)) := by
  classical
  let S : Finset E :=
    Finset.univ.image (fun ij : Fin n × Fin n => d.val ij.1 ij.2) ∪
    Finset.univ.image (fun ij : Fin n × Fin n => (d⁻¹).val ij.1 ij.2)
  obtain ⟨c, I, inst, code, hc, hS, hcode⟩ := scalar O ϖ hp hx hr S
  letI : Fintype I := inst
  have hd : ints O (c • d.val) := by
    intro i j
    exact hS _ (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(i,j), Finset.mem_univ _, rfl⟩))
  have hdi : ints O (c • (d⁻¹).val) := by
    intro i j
    exact hS _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,j), Finset.mem_univ _, rfl⟩))
  let tag (a : V4SuCompatTW.G E n) (i j : Fin n) := code (a.val i j)
  have hy (a b : V4SuCompatTW.G E n) (ha : V4SuCompatTW.K O a) (hb : V4SuCompatTW.K O b) (he : tag a = tag b) :
      ints O ((a*d)⁻¹ * (b*d)).val := by
    have hai : ints O (a⁻¹).val := fun i j => (ha i j).2
    have hdiff : ints O ((c*c)⁻¹ • (b.val - a.val)) := by
      intro i j
      change (c*c)⁻¹ * (b.val i j - a.val i j) ∈ O
      rw [mul_comm, ← div_eq_mul_inv]
      exact hcode _ _ (hb i j).1 (ha i j).1 (congrFun (congrFun he.symm i) j)
    have h := (((hdi.mul hai).mul hdiff).mul hd)
    have hscalar : c * (c*c)⁻¹ * c = 1 := by
      rw [mul_right_comm, mul_inv_cancel₀ (mul_ne_zero hc hc)]
    have dist (r s : E) (X Y : Matrix (Fin n) (Fin n) E) :
        (r • X) * (s • Y) = (r*s) • (X*Y) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [smul_mul_assoc, dist, dist, hscalar, one_smul] at h
    have heq : (d⁻¹).val * (a⁻¹).val * (b.val - a.val) * d.val =
        ((a*d)⁻¹ * (b*d)).val - 1 := by
      rw [mul_sub, sub_mul, mul_assoc _ _ a.val, show (a⁻¹).val * a.val = 1 from a.inv_val,
        mul_one, show (d⁻¹).val * d.val = 1 from d.inv_val, mul_inv_rev]
      simp only [Units.val_mul, mul_assoc]
    rw [heq] at h
    simpa only [sub_add_cancel] using h.add ints.one
  refine ⟨Fin n → Fin n → I, inferInstance, tag, fun a b ha hb he i j =>
    ⟨hy a b ha hb he i j, ?_⟩⟩
  rw [mul_inv_rev, inv_inv]
  exact hy b a hb ha he.symm i j

end V4SuCompatSph4

namespace V4SuCompatSph4
open V4SuCompatTW V4SuCompatInert

theorem reps {G : Type} [Group G] (K : G → Prop) (oneK : K 1)
    (mulK : ∀ {a b}, K a → K b → K (a*b)) (invK : ∀ {a}, K a → K a⁻¹)
    (d : G) (fin : ∃ (I : Type) (_ : Fintype I) (code : G → I),
      ∀ a b, K a → K b → code a = code b → K ((a*d)⁻¹*(b*d))) :
    ∃ (m : ℕ) (k : Fin m → G), 0 < m ∧ (∀ i, K (k i)) ∧ (∃ i, k i = 1) ∧
      (∀ i j, K ((k i * d)⁻¹ * (k j * d)) → i = j) ∧
      (∀ x, K x → ∃ i, K ((k i * d)⁻¹ * (x * d))) := by
  classical
  obtain ⟨I, hI, code, hc⟩ := fin
  let X := {g : G // K g}
  let o : X := ⟨1, oneK⟩
  let s : Setoid X := {
    r := fun a b => K ((a.val * d)⁻¹ * (b.val * d))
    iseqv := {
      refl := by intro a; simpa only [inv_mul_cancel] using oneK
      symm := by
        intro a b h
        simpa only [mul_inv_rev, inv_inv] using invK h
      trans := by
        intro a b c h h'
        have h'' := mulK h h'
        rw [mul_assoc, mul_inv_cancel_left] at h''
        exact h''
    }
  }
  let Q := Quotient s
  let q : X → Q := Quotient.mk s
  let p : Q → X := fun z => if z = q o then o else Quotient.out z
  have hp (z : Q) : q (p z) = z := by
    by_cases h : z = q o
    · subst z
      simp [p]
    · simpa only [p, if_neg h] using (Quotient.out_eq z)
  have hinj : Function.Injective (fun z : Q => code (p z).val) := by
    intro a b h
    have h' : q (p a) = q (p b) :=
      Quotient.sound (hc _ _ (p a).property (p b).property h)
    exact (hp a).symm.trans (h'.trans (hp b))
  letI : Fintype Q := Fintype.ofInjective _ hinj
  let e := Fintype.equivFin Q
  refine ⟨Fintype.card Q, fun i => (p (e.symm i)).val, ?_, fun i => (p _).property,
    ⟨e (q o), ?_⟩, ?_, ?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.zero_le _) (e (q o)).isLt
  · simp [p, o]
  · intro i j h
    have he : q (p (e.symm i)) = q (p (e.symm j)) := Quotient.sound h
    exact e.symm.injective ((hp _).symm.trans (he.trans (hp _)))
  · intro x hx
    let y : X := ⟨x, hx⟩
    refine ⟨e (q y), ?_⟩
    have he : q (p (e.symm (e (q y)))) = q y := by
      rw [e.symm_apply_apply, hp]
    exact Quotient.exact he

end V4SuCompatSph4

namespace V4SuCompatSph4
open V4SuCompatTW V4SuCompatInert
variable {E : Type} [Field E] {n : ℕ} {σ : E ≃+* E} {ϖ : Eˣ}

lemma normal {u v : V4SuCompatTW.G E n} (hu : V4SuCompatTW.N u) (hv : V4SuCompatTW.N v) (a : Fin n → ℤ) :
    V4SuCompatTW.N (u * (D ϖ a * v * (D ϖ a)⁻¹)) := by
  have hh : high 0 u.val := fun i j hij => hu.1 i j hij
  have hc : V4SuCompatTW.N (D ϖ a * v * (D ϖ a)⁻¹) := by
    constructor
    · intro i j h
      change (Matrix.diagonal (fun i => (↑(ϖ ^ a i) : E)) * v.val *
        Matrix.diagonal (fun i => (↑((ϖ ^ a i)⁻¹) : E))) i j = 0
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hv.1 _ _ h, mul_zero, zero_mul]
    · intro i
      change (Matrix.diagonal (fun i => (↑(ϖ ^ a i) : E)) * v.val *
        Matrix.diagonal (fun i => (↑((ϖ ^ a i)⁻¹) : E))) i i = 1
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hv.2, mul_one]
      exact (ϖ ^ a i).val_inv
  have ht : high 0 (D ϖ a * v * (D ϖ a)⁻¹).val := fun i j h => hc.1 i j h
  exact ⟨fun i j h => hh.mul ht i j h, fun i =>
    (hh.diag ht i).trans (by rw [hu.2, hc.2, one_mul])⟩

lemma diag_add (a b : Fin n → ℤ) :
    D ϖ a * D ϖ b = D ϖ (a+b) := by
  apply Units.ext
  change Matrix.diagonal (fun i => (↑(ϖ ^ a i) : E)) * Matrix.diagonal (fun i => (↑(ϖ ^ b i) : E)) =
    Matrix.diagonal (fun i => (↑(ϖ ^ ((a+b) i)) : E))
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp [zpow_add]

lemma permSum {G : Type} [Group G] {m : ℕ} (K : G → Prop)
    (km : ∀ {a b}, K a → K b → K (a*b)) (ki : ∀ {a}, K a → K a⁻¹)
    (f : G → ℂ) (hf : ∀ x k, K k → f (x*k) = f x)
    (b : Fin m → G) (hb : ∀ i, K (b i)) (d : G)
    (hsep : ∀ i j, K ((b i*d)⁻¹*(b j*d)) → i = j)
    (hall : ∀ x, K x → ∃ i, K ((b i*d)⁻¹*(x*d)))
    (l : G) (hl : K l) :
    ∑ i, f (l * (b i*d)) = ∑ i, f (b i*d) := by
  classical
  choose p hp using fun i => hall _ (km hl (hb i))
  have inj : Function.Injective p := by
    intro i j h
    have hh := hp i
    rw [h] at hh
    apply hsep
    convert km (ki hh) (hp j) using 1
    group
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj)
  apply Fintype.sum_equiv e
  intro i
  have hh := hf (b (p i) * d) _ (hp i)
  rw [mul_inv_cancel_left, mul_assoc l] at hh
  exact hh
end V4SuCompatSph4

set_option maxHeartbeats 1800000 in
theorem Conjectures.LanglandsBridges.Assembly.Compat.V4SuInertPrincipalSphericalSums : (by
  classical
  exact
    ∀ (E : Type) [Field E] (O : ValuationSubring E) (σ : E ≃+* E)
      (ϖ : Eˣ) (n : ℕ) (ξ : Multiplicative (Fin n → ℤ) →* ℂˣ),
    let G := (Matrix (Fin n) (Fin n) E)ˣ
    let J := Matrix.of fun i j : Fin n =>
      if i.val + j.val + 1 = n then (-1 : E) ^ i.val else 0
    let U := fun g : G => (g.val.map σ).transpose * J * g.val = J
    let K := fun k : G => U k ∧ ∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O
    let N := fun u : G => U u ∧ (∀ i j, j < i → u.val i j = 0) ∧ ∀ i, u.val i i = 1
    let diag := fun (a : Fin n → ℤ) (d : G) =>
      (∀ i, a i.rev = -a i) ∧ d.val = Matrix.diagonal (fun i => ((ϖ ^ a i : Eˣ) : E))
    let tr := fun (g : G) (f : G → ℂ) (x : G) => f (x * g)
    let model := fun f : G → ℂ => (∀ g, ¬ U g → f g = 0) ∧
      ∀ (a : Fin n → ℤ) (d u k : G), diag a d → N u → K k →
        f (u * d * k) = (ξ (Multiplicative.ofAdd a) : ℂ)
    3 ≤ n → Function.Involutive σ → (∀ x ∈ O, σ x ∈ O) → σ ϖ.val = ϖ.val →
    (∃ c ∈ O, c + σ c = 1) →
    (∀ a : ℤ, ((ϖ ^ a : Eˣ) : E) ∈ O ↔ 0 ≤ a) →
    (∀ x : Eˣ, ∃ a : ℤ, ((x * ϖ ^ (-a) : Eˣ) : E) ∈ O ∧
      (((x * ϖ ^ (-a))⁻¹ : Eˣ) : E) ∈ O) →
    (∃ R : Finset E, ∀ y ∈ O, ∃ r ∈ R, r ∈ O ∧ (y - r) / ϖ.val ∈ O) →
    (∃! f : G → ℂ, model f) ∧
    ∀ f : G → ℂ, model f →
      f 1 = 1 ∧ (∀ k, K k → tr k f = f) ∧
      (∀ d : G, U d → ∃ (m : ℕ) (k : Fin m → G),
        0 < m ∧ (∀ i, K (k i)) ∧ (∃ i, k i = 1) ∧
        (∀ i j, K ((k i * d)⁻¹ * (k j * d)) → i = j) ∧
        (∀ x, K x → ∃ i, K ((k i * d)⁻¹ * (x * d))) ∧
        (∑ i, tr (k i * d) f) = (∑ i, f (k i * d)) • f)) := by
  classical
  intro E _ O σ ϖ n ξ G J U K N diag tr model hn hs ho hp hc hv hx hr
  obtain ⟨_, splitG, uniq, _⟩ :=
    Conjectures.LanglandsBridges.Assembly.Compat.V4SuInertIntegralIwasawaDescent E O σ ϖ n hn hs ho hp hc hv hx
  have ko : K 1 := ⟨V4SuCompatInert.U_one σ, fun i j => ⟨V4SuCompatInert.ints.one i j, by
    rw [inv_one]; exact V4SuCompatInert.ints.one i j⟩⟩
  have km : ∀ {a b : G}, K a → K b → K (a*b) := by
    intro a b ha hb
    have h₁ : V4SuCompatInert.ints O a.val := fun i j => (ha.2 i j).1
    have h₂ : V4SuCompatInert.ints O b.val := fun i j => (hb.2 i j).1
    have h₃ : V4SuCompatInert.ints O (a⁻¹).val := fun i j => (ha.2 i j).2
    have h₄ : V4SuCompatInert.ints O (b⁻¹).val := fun i j => (hb.2 i j).2
    refine ⟨V4SuCompatInert.U_mul ha.1 hb.1, fun i j => ⟨h₁.mul h₂ i j, ?_⟩⟩
    rw [mul_inv_rev]
    exact h₄.mul h₃ i j
  have ki : ∀ {a : G}, K a → K a⁻¹ := by
    intro a ha
    exact ⟨V4SuCompatInert.U_inv ha.1, fun i j => ⟨(ha.2 i j).2, by
      rw [inv_inv]; exact (ha.2 i j).1⟩⟩
  have du {a d} (h : diag a d) : U d := by
    rw [show d = V4SuCompatTW.D ϖ a from Units.ext h.2]
    exact V4SuCompatInert.U_diag hp h.1
  let ch := fun a : Fin n → ℤ => (ξ (Multiplicative.ofAdd a) : ℂ)
  have determined : ∀ f g, model f → model g → f = g := by
    intro f g hf hg
    funext y
    by_cases h : U y
    · obtain ⟨a,d,u,k,ha,hu,hk,rfl⟩ := splitG y h
      exact (hf.2 a d u k ha hu hk).trans (hg.2 a d u k ha hu hk).symm
    exact (hf.1 _ h).trans (hg.1 _ h).symm
  constructor
  · let F : G → ℂ := fun y => if h : U y then ch (splitG y h).choose else 0
    have hF : model F := by
      refine ⟨fun y hy => dif_neg hy, ?_⟩
      intro a d u k ha hu hk
      have h : U (u*d*k) := V4SuCompatInert.U_mul (V4SuCompatInert.U_mul hu.1 (du ha)) hk.1
      dsimp only [F]
      rw [dif_pos h]
      obtain ⟨e,v,l,he,hv',hl,eq⟩ := (splitG _ h).choose_spec
      apply congrArg ch
      apply uniq _ _ e d v u he ha hv' hu
      have eq' : (v*e)⁻¹*(u*d) = l*k⁻¹ := by
        rw [← mul_inv_cancel_right (u*d) k, eq, ← mul_assoc, inv_mul_cancel_left]
      rw [eq']
      exact km hl (ki hk)
    exact ⟨F,hF,fun g hg => determined g F hg hF⟩
  intro f hf
  have right : ∀ x k, K k → f (x*k) = f x := by
    intro x k hk
    by_cases h : U x
    · obtain ⟨a,d,u,l,ha,hu,hl,rfl⟩ := splitG x h
      rw [mul_assoc, hf.2 a d u _ ha hu (km hl hk), hf.2 a d u l ha hu hl]
    have hh : ¬ U (x*k) := fun hh => h (by change V4SuCompatInert.U σ x; simpa only [mul_inv_cancel_right] using V4SuCompatInert.U_mul hh (ki hk).1)
    rw [hf.1 _ hh, hf.1 _ h]
  have left : ∀ a d u, diag a d → N u → ∀ x, U x → f (u*d*x) = ch a * f x := by
    intro a d u ha hu x h
    obtain ⟨b,e,v,l,hb,hv',hl,rfl⟩ := splitG x h
    have hd : d = V4SuCompatTW.D ϖ a := Units.ext ha.2
    have he : e = V4SuCompatTW.D ϖ b := Units.ext hb.2
    subst d e
    have hde : diag (a+b) (V4SuCompatTW.D ϖ a * V4SuCompatTW.D ϖ b) := by
      rw [V4SuCompatSph4.diag_add]
      exact ⟨fun i => by simp [ha.1 i,hb.1 i, add_comm], rfl⟩
    have hw : N (u * (V4SuCompatTW.D ϖ a * v * (V4SuCompatTW.D ϖ a)⁻¹)) :=
      ⟨V4SuCompatInert.U_mul hu.1 (V4SuCompatInert.U_mul (V4SuCompatInert.U_mul (du ha) hv'.1) (V4SuCompatInert.U_inv (du ha))),
        V4SuCompatSph4.normal hu.2 hv'.2 a⟩
    rw [show u * V4SuCompatTW.D ϖ a * (v * V4SuCompatTW.D ϖ b * l) =
      u * (V4SuCompatTW.D ϖ a * v * (V4SuCompatTW.D ϖ a)⁻¹) * (V4SuCompatTW.D ϖ a * V4SuCompatTW.D ϖ b) * l by group,
      hf.2 _ _ _ _ hde hw hl, hf.2 _ _ _ _ hb hv' hl]
    simp only [ch, ofAdd_add, map_mul, Units.val_mul]
  refine ⟨?_, fun k hk => funext fun x => right x k hk, ?_⟩
  · have h1 : diag 0 (1 : G) := ⟨fun i => by simp, by simp [← Matrix.diagonal_one]⟩
    have hN : N 1 := ⟨ko.1, fun i j h => by simp [Matrix.one_apply, ne_of_gt h], fun i => by simp⟩
    simpa using hf.2 _ _ _ _ h1 hN ko
  intro d hd
  obtain ⟨I,inst,co,hco⟩ := V4SuCompatSph4.codes O ϖ hv hx hr d
  obtain ⟨m,b,hm,hb,he,hsep,hall⟩ := V4SuCompatSph4.reps K ko km ki d
    ⟨I, inst, co, fun a b ha hb eq =>
      ⟨V4SuCompatInert.U_mul (V4SuCompatInert.U_inv (V4SuCompatInert.U_mul ha.1 hd)) (V4SuCompatInert.U_mul hb.1 hd),
       hco a b ha.2 hb.2 eq⟩⟩
  refine ⟨m,b,hm,hb,he,hsep,hall,?_⟩
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tr]
  by_cases h : U x
  · obtain ⟨a,e,u,l,ha,hu,hl,rfl⟩ := splitG x h
    rw [hf.2 a e u l ha hu hl, mul_comm (∑ i, f (b i*d)), ← V4SuCompatSph4.permSum K km ki f right b hb d hsep hall l hl,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc (u*e)]
    exact left a e u ha hu _ (V4SuCompatInert.U_mul hl.1 (V4SuCompatInert.U_mul (hb i).1 hd))
  rw [hf.1 _ h, mul_zero]
  apply Finset.sum_eq_zero
  intro i _
  apply hf.1
  intro hh
  exact h (by change V4SuCompatInert.U σ x; simpa only [mul_inv_cancel_right] using V4SuCompatInert.U_mul hh (V4SuCompatInert.U_inv (V4SuCompatInert.U_mul (hb i).1 hd)))
