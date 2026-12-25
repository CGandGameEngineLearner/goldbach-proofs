import Mathlib

theorem supply30 {K : Type} [Field K] [CharZero K] (L : Subalgebra ℤ K)
    (m q : ℕ) (hm : 0 < m) (hq : Nat.Prime q) (hc : Nat.Coprime m q)
    (hi : (q:K)⁻¹ ∈ L) (a b : K) (ha : a ∈ L) (hb : b ∈ L) (he : (2+(m:K)*a)*b=1) :
    {t : K | t ∈ L ∧ t⁻¹ ∈ L}.Infinite ∧
    {t : K | ∃ x ∈ L, ∃ y ∈ L, t = 2+(m:K)*x ∧ t*y = 1}.Infinite := by
  have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hpow : Function.Injective (fun k : ℕ => (q : K)^k) := by
    intro i j h
    apply Nat.pow_right_injective hq.two_le
    apply Nat.cast_injective (R := K)
    simpa only [Nat.cast_pow] using h
  constructor
  · refine Set.infinite_of_injective_forall_mem hpow ?_
    intro k
    exact ⟨L.pow_mem (L.natCast_mem q) k, by rw [← inv_pow]; exact L.pow_mem hi k⟩
  · let t := fun i : ℕ => (2 + (m : K)*a) * (q : K)^(m.totient * i)
    have hne : (2 + (m : K)*a) ≠ 0 := left_ne_zero_of_mul_eq_one he
    have ht : Function.Injective t := by
      intro i j h
      exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hm) (hpow (mul_left_cancel₀ hne h))
    refine Set.infinite_of_injective_forall_mem ht ?_
    intro i
    let k := m.totient * i
    have hc' : Nat.ModEq m 1 (q^k) := by
      rw [show k = m.totient * i from rfl, pow_mul]
      simpa only [one_pow] using ((Nat.ModEq.pow_totient hc.symm).pow i).symm
    obtain ⟨d,hd⟩ := (Nat.modEq_iff_exists_eq_add (Nat.one_le_pow k q hq.pos)).mp hc'
    have hd' : (q:K)^k = 1 + (m:K)*d := by
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
        congrArg (fun n : ℕ => (n : K)) hd
    have htwo : (2 : K) ∈ L := by simp
    refine ⟨a * (q:K)^k + 2*d,
      L.add_mem (L.mul_mem ha (L.pow_mem (L.natCast_mem q) k)) (L.mul_mem htwo (L.natCast_mem d)),
      b * ((q:K)⁻¹)^k, L.mul_mem hb (L.pow_mem hi k), ?_, ?_⟩
    · change (2+(m:K)*a)*(q:K)^k = _
      rw [hd']
      ring
    · change (2+(m:K)*a)*(q:K)^k * (b * ((q:K)⁻¹)^k) = 1
      rw [mul_mul_mul_comm, he, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, one_mul]


private theorem clear30 {K ι : Type} [Field K] (f : MvPolynomial ι K)
    (L : ι → K → K) (k : ℕ) (l : ι → Polynomial K)
    (hl : ∀ i t, t ≠ 0 → (l i).eval t = L i t * t ^ k) :
    ∃ (p : Polynomial K) (n : ℕ), ∀ t : K, t ≠ 0 →
      p.eval t = MvPolynomial.eval (fun i => L i t) f * t ^ n := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨p,n,hp⟩ := hf
    obtain ⟨q,m,hq⟩ := hg
    refine ⟨p * Polynomial.X ^ m + q * Polynomial.X ^ n, n + m, ?_⟩
    intro t ht
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hp t ht, hq t ht,
      Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, map_add, pow_add]
    ring
  | mul_X f i hf =>
    obtain ⟨p,n,hp⟩ := hf
    refine ⟨p * l i, n + k, ?_⟩
    intro t ht
    rw [Polynomial.eval_mul, hp t ht, hl i t ht, map_mul, MvPolynomial.eval_X, pow_add]
    ring

theorem line30 {K ι : Type} [Field K] (f : MvPolynomial ι K) (s : Set K)
    (hs : s.Infinite) (u v w : ι → K)
    (h : ∀ t ∈ s, t ≠ 0 →
      MvPolynomial.eval (fun i => u i + v i * t + w i * t⁻¹) f = 0) :
    ∀ t : K, t ≠ 0 → MvPolynomial.eval (fun i => u i + v i * t + w i * t⁻¹) f = 0 := by
  let L := fun i t => u i + v i * t + w i * t⁻¹
  let l := fun i => (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X) *
    Polynomial.X + Polynomial.C (w i)
  have hl : ∀ i t, t ≠ 0 → (l i).eval t = L i t * t ^ 1 := by
    intro i t ht
    simp only [l, L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, pow_one]
    rw [add_mul (u i + v i * t), mul_assoc (w i), inv_mul_cancel₀ ht, mul_one]
  obtain ⟨p,n,hp⟩ := clear30 f L 1 l hl
  have hzero : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (hs.sdiff (Set.finite_singleton (0 : K))).mono
    intro t ht
    change p.eval t = 0
    rw [hp t ht.2, show MvPolynomial.eval (fun i => L i t) f = 0 from h t ht.1 ht.2, zero_mul]
  intro t ht
  have e := hp t ht
  rw [hzero, Polynomial.eval_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero _ ht)

theorem poly30 {K ι : Type} [Field K] (f : MvPolynomial ι K) (s : Set K)
    (hs : s.Infinite) (l : ι → Polynomial K)
    (h : ∀ t ∈ s, MvPolynomial.eval (fun i => (l i).eval t) f = 0) :
    ∀ t : K, MvPolynomial.eval (fun i => (l i).eval t) f = 0 := by
  have aux (g : MvPolynomial ι K) : ∃ p : Polynomial K,
      ∀ t, p.eval t = MvPolynomial.eval (fun i => (l i).eval t) g := by
    induction g using MvPolynomial.induction_on with
    | C a => exact ⟨Polynomial.C a, by simp⟩
    | add g q hg hq =>
      obtain ⟨p,hp⟩ := hg
      obtain ⟨r,hr⟩ := hq
      exact ⟨p+r, by intro t; rw [Polynomial.eval_add, hp, hr, map_add]⟩
    | mul_X g i hg =>
      obtain ⟨p,hp⟩ := hg
      exact ⟨p * l i, by intro t; rw [Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X]⟩
  obtain ⟨p,hp⟩ := aux f
  have hzero : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hs.mono
    intro t ht
    exact (hp t).trans (h t ht)
  intro t
  rw [← hp, hzero, Polynomial.eval_zero]


namespace Chart30
noncomputable section
def S {K : Type} [Field K] {n : ℕ} (c : Fin (n+1) → K) := ∑ i : Fin (n+1), if i.val ≥ 2 then (c i)^2 else 0
def pt {K : Type} [Field K] {n : ℕ} (x y : K) (c : Fin (n+1) → K) (i : Fin (n+1)) :=
  if i.val = 0 then x else if i.val = 1 then y else c i
end
end Chart30
theorem extend30 {K ι : Type} [Field K] (f : MvPolynomial ι K) (s : Set K)
    (hs : s.Infinite) (z : K → ι → K)
    (hz : ∀ i, ∃ a b c : K, ∀ t, z t i = a + b*t + c*t⁻¹)
    (h : ∀ t ∈ s, t ≠ 0 → MvPolynomial.eval (z t) f = 0) :
    ∀ t : K, t ≠ 0 → MvPolynomial.eval (z t) f = 0 := by
  choose u v w e using hz
  have he (t : K) : z t = fun i => u i + v i * t + w i * t⁻¹ := funext fun i => e i t
  intro t ht
  rw [he]
  exact line30 f s hs u v w (fun k hk hh => by rw [← he]; exact h k hk hh) t ht

namespace Chart30
theorem ptS {K : Type} [Field K] {n : ℕ} (x y : K) (c : Fin (n+1) → K) :
    S (pt x y c) = S c := by
  unfold S
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val ≥ 2
  · simp [pt,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega]
  · simp [hi]

theorem pt_self {K : Type} [Field K] {n : ℕ} (z : Fin (n+1) → K) :
    pt (z 0) (z (Fin.ofNat (n+1) 1)) z = z := by
  funext i
  unfold pt
  split
  · rename_i h
    rw [show i = 0 from Fin.ext h]
  split
  · rename_i h
    have hi := i.isLt
    rw [show i = Fin.ofNat (n+1) 1 by
          apply Fin.ext
          change i.val = 1 % (n+1)
          rw [Nat.mod_eq_of_lt (by omega),h]]
  · rfl
end Chart30

open Chart30


namespace Chart30
open Polynomial in
theorem varyTail {K : Type} [Field K] {n : ℕ} (L : Subalgebra ℤ K) (hL : (L : Set K).Infinite)
    (f : MvPolynomial (Option (Fin (n+1))) K) (b x A : K)
    (h : ∀ c : Fin (n+1) → K, (∀ i, c i ∈ L) →
      MvPolynomial.eval (fun i => i.elim b (pt x ((A - S c) * x⁻¹) c)) f = 0) :
    ∀ c : Fin (n+1) → K,
      MvPolynomial.eval (fun i => i.elim b (pt x ((A - S c) * x⁻¹) c)) f = 0 := by
  classical
  let v := fun c : Fin (n+1) → K =>
    fun i : Option (Fin (n+1)) => i.elim b (pt x ((A - S c) * x⁻¹) c)
  have step (s : Finset (Fin (n+1))) : ∀ c : Fin (n+1) → K,
      (∀ i, i ∉ s → c i ∈ L) → MvPolynomial.eval (v c) f = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun c hc => h c (fun i => hc i (Finset.notMem_empty i))
    | @insert j s _ ih =>
      intro c hc
      let u := fun (t : K) (i : Fin (n+1)) => if i = j then t else c i
      let D := fun i : Fin (n+1) => if i = j then (X : Polynomial K) else C (c i)
      let T := ∑ i : Fin (n+1), if i.val ≥ 2 then (D i)^2 else 0
      let l := fun i : Option (Fin (n+1)) => i.elim (C b) (fun k =>
        if k.val = 0 then C x else if k.val = 1 then (C A - T) * C (x⁻¹) else D k)
      have ed (t : K) (i : Fin (n+1)) : (D i).eval t = u t i := by
        by_cases hij : i = j <;> simp [D, u, hij]
      have et (t : K) : T.eval t = S (u t) := by
        unfold T S
        rw [eval_finsetSum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i.val ≥ 2 <;> simp [hi, eval_pow, ed]
      have el (t : K) : (fun i => (l i).eval t) = v (u t) := by
        funext i
        cases i with
        | none => exact eval_C
        | some i =>
          by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;>
            simp only [v, pt, l, Option.elim_some, h0, h1, ite_true, ite_false, Nat.one_ne_zero, Nat.zero_ne_one, eval_C, eval_mul, eval_sub, et, ed]
      have hall : ∀ t ∈ (L : Set K), MvPolynomial.eval (fun i => (l i).eval t) f = 0 := by
        intro t ht
        rw [el]
        apply ih
        intro i hi
        by_cases hij : i = j
        · simpa [u, hij] using (show t ∈ L from ht)
        · simpa [u, hij] using hc i (by simp [hij, hi])
      have hlast := poly30 f (L : Set K) hL l hall (c j)
      have hu : u (c j) = c := by
        funext i
        by_cases hij : i = j <;> simp [u, hij]
      rwa [el, hu] at hlast
  exact fun c => step Finset.univ c (fun i hi => (hi (Finset.mem_univ i)).elim)
end Chart30


set_option maxHeartbeats 6300000 in
theorem Conjectures.CenterManuscripts.PrimeDenseFibres : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (O : Subalgebra ℤ K), Module.Finite ℤ O → (∀ x : K, ∃ d : ℕ, 0 < d ∧ (d:K)*x ∈ O) → ∀ m q : ℕ, 0 < m → Nat.Prime q → Nat.Coprime m q → ∀ a ∈ O, ∀ b : K, (q:K)*b ∈ O → (2+m*a)*b=1 → let L := Algebra.adjoin ℤ (insert (q:K)⁻¹ (O : Set K)); ∀ n : ℕ, let Q := fun z : Fin (n+1) → K => if n = 0 then z 0 else z 0*z (Fin.ofNat (n+1) 1) + ∑ i : Fin (n+1), if i.val ≥ 2 then z i ^ 2 else 0; ∀ f : MvPolynomial (Option (Fin (n+1))) K, (∀ (z : Fin (n+1) → K) (y : K), (∀ i, z i ∈ L) → y ∈ L → (2+m*Q z)*y=1 → MvPolynomial.eval (fun i => i.elim y z) f = 0) → ∀ (z : Fin (n+1) → K) (y : K), (2+m*Q z)*y=1 → MvPolynomial.eval (fun i => i.elim y z) f = 0) := by
  classical
  intro K inst nf O _ _ m q hm hq hc a ha b hb he L n Q f h z y hy
  have mq : (q:K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have mm : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have incl : ∀ r ∈ O, r ∈ L := fun _ hr => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hr)
  have hi : (q:K)⁻¹ ∈ L := Algebra.subset_adjoin (Set.mem_insert _ _)
  have bl := L.mul_mem hi (incl _ hb)
  rw [inv_mul_cancel_left₀ mq] at bl
  obtain ⟨units,vals⟩ := supply30 L m q hm hq hc hi a b (incl _ ha) bl he
  have hL : (L : Set K).Infinite := units.mono (show {t : K | t ∈ L ∧ t⁻¹ ∈ L} ⊆ (L : Set K) from fun _ h => h.1)
  let V := {t : K | ∃ x ∈ L, ∃ y ∈ L, t = 2+(m:K)*x ∧ t*y = 1}
  let ev := fun (b : K) (c : Fin (n+1) → K) =>
    MvPolynomial.eval (fun i : Option (Fin (n+1)) => i.elim b c) f
  let A := fun t : K => (t-2) / (m:K)
  have eqA (r : K) : A (2+(m:K)*r) = r := by dsimp [A]; field_simp; ring
  have vy (t r : K) (e : t*r = 1) : r = t⁻¹ := by
    exact (inv_eq_of_mul_eq_one_right e).symm
  have val' (t : K) (ht : t ∈ V) : A t ∈ L ∧ t⁻¹ ∈ L ∧ (2+(m:K)*A t)*t⁻¹ = 1 := by
    obtain ⟨r,hr,s,hs,ht',he'⟩ := ht
    rw [← vy _ _ he',ht',eqA]
    exact ⟨hr,hs,ht' ▸ he'⟩
  have ey := vy _ _ hy
  have hnz := left_ne_zero_of_mul_eq_one hy
  by_cases hn : n = 0
  · have key : ∀ t : K, t ≠ 0 → ev t⁻¹ (fun _ => A t) = 0 := by
      apply extend30 f V vals (fun t i => i.elim t⁻¹ (fun _ => A t))
      · rintro (_|i)
        · exact ⟨0,0,1,by simp⟩
        · exact ⟨-2/(m:K),(m:K)⁻¹,0,by intro t; simp [A,div_eq_mul_inv];ring⟩
      · intro t ht _
        obtain ⟨ha',hb',e⟩ := val' t ht
        exact h _ _ (fun _ => ha') hb' (by simpa [Q,hn] using e)
    have ez : (fun _ : Fin (n+1) => A (2+(m:K)*Q z)) = z := by
      funext i
      have : i = 0 := Fin.ext (by have := i.isLt; simp; omega)
      simp [this,eqA,Q,hn]
    have hk := key _ hnz
    rw [ez,← ey] at hk
    exact hk
  have fone : (Fin.ofNat (n+1) 1).val = 1 := Nat.mod_eq_of_lt (by omega)
  have qpt (x r : K) (c : Fin (n+1) → K) : Q (pt x r c) = x*r + S c := by
    change (if n = 0 then _ else _ + S _) = _
    rw [if_neg hn,ptS]
    simp [pt,hn, Nat.pos_of_ne_zero hn]
  have first (t : K) (ht : t ∈ V) (x : K) (hx : x ≠ 0) (c : Fin (n+1) → K) :
      ev t⁻¹ (pt x ((A t - S c) * x⁻¹) c) = 0 := by
    refine varyTail L hL f _ _ _ ?_ c
    intro v hv
    let U := {r : K | r ∈ L ∧ r⁻¹ ∈ L}
    refine extend30 f U units (fun r i => i.elim t⁻¹ (pt r ((A t - S v)*r⁻¹) v)) ?_ ?_ x hx
    · rintro (_|i)
      · exact ⟨t⁻¹,0,0,by simp⟩
      · by_cases i0 : i.val = 0
        · exact ⟨0,1,0,by simp [pt,i0]⟩
        by_cases i1 : i.val = 1
        · exact ⟨0,0,A t-S v,by simp [pt,i0,i1]⟩
        exact ⟨v i,0,0,by simp [pt,i0,i1]⟩
    · intro r hr hr0
      obtain ⟨ha',hb',e⟩ := val' t ht
      have sv : S v ∈ L := by
        apply L.sum_mem
        intro i _
        split
        · exact L.pow_mem (hv i) _
        · exact L.zero_mem
      refine h _ _ ?_ hb' ?_
      · intro i
        unfold pt
        split
        · exact hr.1
        split
        · exact L.mul_mem (L.sub_mem ha' sv) hr.2
        · exact hv i
      · rw [qpt,show r * ((A t - S v)*r⁻¹) + S v = A t by field_simp;ring]
        exact e
  have allT (x : K) (hx : x ≠ 0) (c : Fin (n+1) → K) (t : K) (ht : t ≠ 0) :
      ev t⁻¹ (pt x ((A t - S c)*x⁻¹) c) = 0 := by
    refine extend30 f V vals (fun r i => i.elim r⁻¹ (pt x ((A r-S c)*x⁻¹) c)) ?_
      (fun r hr _ => first r hr x hx c) t ht
    rintro (_|i)
    · exact ⟨0,0,1,by simp⟩
    by_cases i0 : i.val = 0
    · exact ⟨x,0,0,by simp [pt,i0]⟩
    by_cases i1 : i.val = 1
    · exact ⟨(-2/(m:K)-S c)*x⁻¹,(m:K)⁻¹*x⁻¹,0,by intro r; simp [pt,i0,i1,A,div_eq_mul_inv]; ring⟩
    exact ⟨c i,0,0,by simp [pt,i0,i1]⟩
  let r := z (Fin.ofNat (n+1) 1)
  let T := fun x : K => 2+(m:K)*(x*r+S z)
  have gen (x : K) (hx : x ≠ 0) (ht : T x ≠ 0) : ev (T x)⁻¹ (pt x r z) = 0 := by
    have hv := allT x hx z _ ht
    have er : (A (T x)-S z)*x⁻¹ = r := by dsimp [T]; rw [eqA, add_sub_cancel_right]; field_simp
    rwa [er] at hv
  have gz : T (z 0) = 2+(m:K)*Q z := by
    have hq' := qpt (z 0) r z
    rw [show pt (z 0) r z = z from pt_self z] at hq'
    rw [hq']
  have nn : T (z 0) ≠ 0 := by rw [gz]; exact hnz
  suffices ev (T (z 0))⁻¹ (pt (z 0) r z) = 0 by
    rw [gz,← ey,show pt (z 0) r z = z from pt_self z] at this
    exact this
  by_cases hr : r = 0
  · let l : Option (Fin (n+1)) → Polynomial K := fun i => i.elim (Polynomial.C (T (z 0))⁻¹)
      (fun j => if j.val=0 then Polynomial.X else Polynomial.C (pt (z 0) r z j))
    have el (x : K) : (fun i => (l i).eval x) = (fun i : Option (Fin (n+1)) => i.elim (T x)⁻¹ (pt x r z)) := by
      funext i
      cases i with
      | none => simp [l,T,hr]
      | some j => by_cases hj : j = 0 <;> simp [l,hj,pt]
    have hv := poly30 f _ (hL.sdiff (Set.finite_singleton (0:K))) l (by
      intro x hx
      rw [el]
      exact gen x (by exact hx.2) (by simpa [T,hr] using nn)) (z 0)
    rw [el] at hv
    exact hv
  let w := fun t => (A t - S z)*r⁻¹
  have hw (x) : w (T x)=x := by dsimp [w,T]; rw [eqA,add_sub_cancel_right]; field_simp
  have ht (t) : T (w t)=t := by dsimp [T,w,A]; field_simp; ring
  have last (t : K) (h0 : t ≠ 0) : ev t⁻¹ (pt (w t) r z) = 0 := by
    refine extend30 f _ (hL.sdiff (Set.finite_singleton (T 0)))
      (fun t i => i.elim t⁻¹ (pt (w t) r z)) ?_ ?_ t h0
    · rintro (_|i)
      · exact ⟨0,0,1,by simp⟩
      by_cases i0 : i.val = 0
      · exact ⟨(-2/(m:K)-S z)*r⁻¹,(m:K)⁻¹*r⁻¹,0,by intro t; simp [pt,i0,w,A,div_eq_mul_inv]; ring⟩
      exact ⟨pt (z 0) r z i,0,0,by simp [pt,i0]⟩
    · intro t hmem hne
      have hw' : w t ≠ 0 := fun e => hmem.2 (show t=T 0 by rw [← ht t,e])
      have hv := gen (w t) hw' (by rwa [ht])
      rw [ht] at hv
      exact hv
  have hv := last _ nn
  rwa [hw] at hv
