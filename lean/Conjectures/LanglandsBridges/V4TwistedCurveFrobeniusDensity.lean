import Mathlib

noncomputable section
open Filter Topology Finset
namespace TwReturn
open scoped Classical

lemma returning {n : ℕ} (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1) (b : ℕ) (hb : 0 < b) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ (∀ t, b ∣ r t) ∧
      ∀ j, Tendsto (fun t => z j ^ r t) atTop (𝓝 (if ‖z j‖ = 1 then (1:ℂ) else 0)) := by
  classical
  let x : Fin n → Circle := fun j =>
    if h : ‖z j‖ = 1 then ⟨z j,by change z j ∈ Metric.sphere (0:ℂ) 1;simpa [Metric.mem_sphere]⟩ else 1
  obtain ⟨f,hf,c⟩ := (mapClusterPt_one_atTop_pow (x ^ b)).tendsto_subseq
  have lim : Tendsto (fun t => b * f t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left (f t) hb) hf.tendsto_atTop
  refine ⟨_,lim,fun _ => dvd_mul_right _ _,fun j => ?_⟩
  by_cases h : ‖z j‖ = 1
  · have a := (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp c j)
    change Tendsto (fun t => ((((x^b)^f t) j : Circle) : ℂ)) atTop (𝓝 ((1 : Circle):ℂ)) at a
    simp only [Pi.pow_apply,Circle.coe_pow,Circle.coe_one] at a
    simpa [x,h,pow_mul] using a
  rw [if_neg h]
  exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (lt_of_le_of_ne (hz j) h)).comp lim

lemma totalLim {n : ℕ} (a : Fin n → ℂ) (Q R : ℝ) (hQ : 1 < Q)
    (qr : Q ≤ R) (ha : ∀ j, ‖a j‖ ≤ R) (B : ℕ → ℕ)
    (eq : ∀ r : ℕ, 0 < r → (B r : ℂ) = 1 + (Q:ℂ)^r - ∑ j,a j ^ r)
    (b : ℕ) (hb : 0 < b) :
    let S := univ.filter (fun j => ‖a j‖ = R)
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ (∀ t, b ∣ r t) ∧
      ∀ d : ℕ, Tendsto (fun t => (B (r t+d) : ℝ) / R ^ (r t+d)) atTop
        (𝓝 ((if Q = R then 1 else 0) - (∑ j ∈ S, (a j / (R:ℂ))^d).re)) := by
  classical
  intro S
  have hr : 1 < R := hQ.trans_le qr
  have h : 0 < R := by linarith
  let z := fun j => a j / (R : ℂ)
  have le (j) : ‖z j‖ ≤ 1 := by
    simp only [z,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
    exact (div_le_one h).mpr (ha j)
  obtain ⟨r,lim,dv,ret⟩ := returning z le b hb
  refine ⟨r,lim,dv,fun d => ?_⟩
  have l : Tendsto (fun t => r t+d) atTop atTop := tendsto_atTop_mono (fun t => Nat.le_add_right _ d) lim
  have small : Tendsto (fun t => (1/R)^(r t+d)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one h).mpr hr)).comp l
  have mid : Tendsto (fun t => (Q/R)^(r t+d)) atTop (𝓝 (if Q = R then 1 else 0)) := by
    split
    · next e => simp [e,h.ne']
    · next e => exact (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (by linarith) h.le)
        ((div_lt_one h).mpr (lt_of_le_of_ne qr e))).comp l
  have sumlim : Tendsto (fun t => ∑ j, z j ^ (r t + d)) atTop
      (𝓝 (∑ j ∈ S, z j ^ d)) := by
    unfold S
    rw [sum_filter]
    apply tendsto_finsetSum
    intro j _
    have e : ‖z j‖ = 1 ↔ ‖a j‖ = R := by
      simp only [z,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,div_eq_one_iff_eq h.ne']
    simpa [e,pow_add,ite_mul] using (ret j).mul_const (z j ^ d)
  have w := (small.add mid).sub (Complex.continuous_re.tendsto _ |>.comp sumlim)
  rw [zero_add] at w
  refine w.congr' ?_
  filter_upwards [l.eventually (eventually_gt_atTop 0)] with t ht
  change (1/R)^(r t+d) + (Q/R)^(r t+d) - (∑ j,z j^(r t+d)).re = _
  have q := congrArg Complex.re (eq (r t+d) ht)
  simp only [Complex.natCast_re,Complex.sub_re,Complex.add_re,Complex.one_re,
    ← Complex.ofReal_pow, Complex.ofReal_re] at q
  rw [q,div_pow,div_pow,one_pow]
  simp only [z,div_pow,← Finset.sum_div,← Complex.ofReal_pow,Complex.div_ofReal_re]
  ring

lemma positive {n : ℕ} (a : Fin n → ℂ) (Q : ℝ) (hQ : 1 < Q)
    (B : ℕ → ℕ) (eq : ∀ r : ℕ, 0 < r → (B r : ℂ) = 1 + (Q:ℂ)^r - ∑ j,a j ^ r)
    (ne : ∀ j, a j ≠ Q) (b : ℕ) (hb : 0 < b) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ (∀ t, b ∣ r t) ∧
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun t => (B (r t+1) : ℝ) / Q ^ (r t+1)) atTop (𝓝 c) := by
  classical
  let D := insert Q (univ.image fun j => ‖a j‖)
  obtain ⟨R,rd,mx⟩ := exists_max_image D id (insert_nonempty _ _)
  have qr : Q ≤ R := mx _ (mem_insert_self _ _)
  have ha (j) : ‖a j‖ ≤ R := mx _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)))
  obtain ⟨r,lim,dv,v⟩ := totalLim a Q R hQ qr ha B eq b hb
  have z := ge_of_tendsto (v 0) (b := 0) (Eventually.of_forall fun _ => by
    have : 0 < R := by linarith
    positivity)
  let S := univ.filter fun j => ‖a j‖ = R
  have bnd : (S.card:ℝ) ≤ (if Q = R then 1 else 0) := by
    simpa [S,sub_nonneg] using z
  have same : Q = R := by
    by_contra e
    rw [if_neg e] at bnd
    rcases mem_insert.mp rd with h|h
    · exact e h.symm
    obtain ⟨j,jm,hj⟩ := mem_image.mp h
    have ok : 0 < S.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨jm,hj⟩⟩
    exact (not_lt.mpr bnd) (by exact_mod_cast ok)
  subst R
  rw [if_pos rfl] at bnd
  have one : S.card ≤ 1 := by exact_mod_cast bnd
  refine ⟨r,lim,dv,_,?_,v 1⟩
  simp only [if_pos rfl,pow_one,sub_pos]
  change (∑ j ∈ S,a j / (Q:ℂ)).re < 1
  rcases S.eq_empty_or_nonempty with h|⟨j,hj⟩
  · simp [h]
  have eqj : S = {j} := by
    ext t
    exact ⟨fun h => mem_singleton.mpr (card_le_one.mp one t h j hj),fun h =>
      (mem_singleton.mp h).symm ▸ hj⟩
  have hj' : ‖a j‖ = Q := (mem_filter.mp hj).2
  rw [eqj,sum_singleton,Complex.div_ofReal_re,div_lt_one (by linarith : 0 < Q)]
  apply lt_of_le_of_ne ((Complex.re_le_norm _).trans_eq hj')
  intro e
  have u := Complex.normSq_eq_norm_sq (a j)
  rw [Complex.normSq_apply,hj',e] at u
  apply ne j
  apply Complex.ext
  · simpa using e
  · rw [Complex.ofReal_im]; nlinarith [sq_nonneg (a j).im]

lemma errorSmall (q m C E : ℕ) (hq : 1 < q) (hm : 0 < m) :
    Tendsto (fun r : ℕ => ((m:ℝ) * r * C * Real.sqrt (q:ℝ) ^ (m*r) + E) /
        ((q:ℝ)^m)^r) atTop (𝓝 0) := by
  have h : 1 < (q:ℝ) := by exact_mod_cast hq
  have s : Real.sqrt (q:ℝ) < q := Real.sqrt_lt' (by linarith) |>.mpr (by nlinarith)
  have l := tendsto_self_mul_const_pow_of_lt_one (r := Real.sqrt (q:ℝ)^m / (q:ℝ)^m)
    (by positivity) ((div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ s (by positivity) hm.ne'))
  have u := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1/((q:ℝ)^m))
    (by positivity) ((div_lt_one (by positivity)).mpr (one_lt_pow₀ h hm.ne'))
  have w := (l.const_mul ((m:ℝ)*C)).add (u.const_mul (E:ℝ))
  simp only [mul_zero,zero_add] at w
  refine w.congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [pow_mul,div_pow,div_pow,one_pow];ring

lemma liftSmall {Y H : Type} [Group H] [Fintype H] (P : ℕ → Finset Y)
    (q C : ℕ) (hq : 1 < q) (bd : ∀ e, e * (P e).card ≤ C * q ^ e)
    (f : Y → H) (g : H) (t : ℕ)
    (no : ∀ y ∈ P t, ∀ a : H, a * f y * a⁻¹ ≠ g) :
    let lifts := ∑ e ∈ Finset.Icc 1 t, if e ∣ t then
        ∑ y ∈ P e, e * (Finset.univ.filter (fun a : H =>
          a * f y ^ (t / e) * a⁻¹ = g)).card
      else 0
    (lifts:ℝ) ≤ (t:ℝ) * ↑(C * Fintype.card H) * Real.sqrt (q:ℝ) ^ t := by
  classical
  intro lifts
  have h : 1 < (q:ℝ) := by exact_mod_cast hq
  have hs : 1 ≤ Real.sqrt (q:ℝ) := Real.one_le_sqrt.mpr h.le
  let v := (↑(C * Fintype.card H) : ℝ) * Real.sqrt (q:ℝ) ^ t
  suffices (lifts:ℝ) ≤ ∑ _e ∈ Finset.Icc 1 t, v by
    simpa [sum_const,Nat.card_Icc,v,mul_assoc] using this
  unfold lifts
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro e he
  have np : 0 < e := (mem_Icc.mp he).1
  have non : 0 ≤ v := by unfold v;positivity
  split
  · next dvd =>
    by_cases et : e = t
    · subst e
      have z (y) (hy : y ∈ P t) :
          (Finset.univ.filter (fun a : H => a * f y ^ (t / t) * a⁻¹ = g)).card = 0 := by
        rw [Nat.div_self np,pow_one,card_eq_zero]
        exact eq_empty_of_forall_notMem (fun a ha => no y hy a (mem_filter.mp ha).2)
      rw [sum_eq_zero (fun y hy => by rw [z y hy,mul_zero]), Nat.cast_zero]
      exact non
    have top : 2 * e ≤ t := by
      have p := Nat.div_pos (mem_Icc.mp he).2 np
      have r : 2 ≤ t/e := by
        by_contra! s
        exact et (Nat.eq_of_dvd_of_div_eq_one dvd (by omega))
      exact (Nat.mul_le_mul_right e r).trans_eq (Nat.div_mul_cancel dvd)
    have hpow : (q:ℝ)^e ≤ Real.sqrt (q:ℝ)^t := calc
      _ = Real.sqrt (q:ℝ)^(2*e) := by rw [pow_mul,Real.sq_sqrt (by positivity)]
      _ ≤ _ := pow_le_pow_right₀ hs top
    have inn : (∑ y ∈ P e, e * (Finset.univ.filter (fun a : H =>
          a * f y ^ (t / e) * a⁻¹ = g)).card) ≤ C * Fintype.card H * q^e := by
      calc
        _ ≤ ∑ _y ∈ P e, e * Fintype.card H := sum_le_sum fun y _ =>
          Nat.mul_le_mul_left e (card_le_univ _)
        _ = e * (P e).card * Fintype.card H := by simp [mul_comm,mul_assoc,mul_left_comm]
        _ ≤ C * q^e * Fintype.card H := Nat.mul_le_mul_right _ (bd e)
        _ = _ := by ring
    apply (Nat.cast_le (α := ℝ)).mpr inn |>.trans
    rw [Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  · simpa using non


end TwReturn
end
open TwReturn Filter Topology
set_option maxHeartbeats 2400000 in

theorem Conjectures.LanglandsBridges.V4TwistedCurveFrobeniusDensity : (by
  classical
  exact
    ∀ (q C : ℕ) (G W Y : Type) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Group W]
      (i : W →* G) (F : Y → W) (d : Y → ℕ) (P : ℕ → Finset Y),
    1 < q → DenseRange i →
    (∀ U : Set G, IsOpen U → 1 ∈ U → ∃ K : Subgroup G, K.Normal ∧
      IsOpen (K : Set G) ∧ (K : Set G) ⊆ U) →
    (∀ y, 0 < d y) → (∀ e y, y ∈ P e ↔ d y = e) →
    (∀ e, e * (P e).card ≤ C * q ^ e) →
    (∀ (H : Type) [Group H] [Fintype H] (π : G →* H),
      Function.Surjective π → IsOpen (π.ker : Set G) →
      ∀ g : H,
      let lifts := fun (t : ℕ) (h : H) =>
        ∑ e ∈ Finset.Icc 1 t, if e ∣ t then
          ∑ y ∈ P e, e * (Finset.univ.filter (fun a : H =>
            a * π (i (F y)) ^ (t / e) * a⁻¹ = h)).card
        else 0
      ∃ (m n err : ℕ) (α : Fin n → ℂ) (A : ℕ → ℕ), 0 < m ∧
        (∀ j, α j ^ 2 ≠ ((q : ℂ) ^ m) ^ 2) ∧
        ∀ r : ℕ, 0 < r →
          (A r : ℂ) = 1 + (q : ℂ) ^ (m * r) - ∑ j, α j ^ r ∧
          A r ≤ lifts (m * r) (g ^ r) + err) →
    ∀ N : ℕ, Dense {x : G | ∃ y : Y, N ≤ d y ∧
      ∃ w : W, x = i (w * F y * w⁻¹)}) := by
  classical
  intro q C G W Y _ _ _ _ _ _ i F d P hq den bo _ hd bd data N
  apply dense_iff_inter_open.mpr
  intro O ho hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨K,kn,ko,ks⟩ := bo ((x * ·) ⁻¹' O) (ho.preimage (continuous_const.mul continuous_id))
    (by simpa using hx)
  letI : K.Normal := kn
  letI : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology ko
  letI : Finite (G ⧸ K) := finite_of_compact_of_discrete
  letI : Fintype (G ⧸ K) := Fintype.ofFinite _
  let π := QuotientGroup.mk' K
  have sur : Function.Surjective π := QuotientGroup.mk_surjective
  have kernel : IsOpen (π.ker : Set G) := by
    change IsOpen (((QuotientGroup.mk' K).ker) : Set G)
    rwa [QuotientGroup.ker_mk']
  let g := π x
  obtain ⟨m,n,E,a,A,hm,ne,form⟩ := data _ π sur kernel g
  have h : 1 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨r,lim,dv,c,cp,lc⟩ := TwReturn.positive a ((q:ℝ)^m) (one_lt_pow₀ h hm.ne') A
    (fun j hj => by simpa [pow_mul] using (form j hj).1)
    (fun j hj => ne j (by rw [hj];simp)) (orderOf g) (orderOf_pos _)
  have tr : Tendsto (fun j => r j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ _) lim
  have zero := (errorSmall q m (C * Fintype.card (G ⧸ K)) E hq hm).comp tr
  obtain ⟨j,lt,big⟩ := ((zero.eventually_lt lc cp).and (tr.eventually (eventually_ge_atTop N))).exists
  let u := r j + 1
  let t := m*u
  have gun : g^u = g := by
    obtain ⟨v,e⟩ := dv j
    unfold u
    rw [e,pow_succ,pow_mul,pow_orderOf_eq_one,one_pow,one_mul]
  have hit : ∃ y ∈ P t, ∃ b : G ⧸ K, b * π (i (F y)) * b⁻¹ = g := by
    by_contra! miss
    have bound := liftSmall P q C hq bd (fun y => π (i (F y))) g t miss
    have sup := (form u (Nat.succ_pos _)).2
    rw [gun] at sup
    have st := (Nat.cast_le (α := ℝ)).mpr sup
    rw [Nat.cast_add] at st
    have final := st.trans (add_le_add_left bound (E:ℝ))
    change (A u : ℝ) ≤ (↑(m*u) : ℝ) * ↑(C * Fintype.card (G ⧸ K)) *
      Real.sqrt (q:ℝ) ^ (m*u) + E at final
    rw [Nat.cast_mul] at final
    exact (not_lt.mpr (div_le_div_of_nonneg_right final (by positivity : 0 ≤ ((q:ℝ)^m)^u))) lt
  obtain ⟨y,hy,b,eq⟩ := hit
  have full : DenseRange (π ∘ i) :=
    (sur.denseRange.comp den (show Continuous π from continuous_quotient_mk'))
  obtain ⟨w,hw⟩ := denseRange_discrete.mp full b
  let z := i (w * F y * w⁻¹)
  have e : π x = π z := by
    change π (i w) = b at hw
    unfold z
    rw [map_mul,map_inv,map_mul,map_mul,map_inv,map_mul,hw]
    exact eq.symm
  have zo : z ∈ O := by
    have a' : x⁻¹*z ∈ K := QuotientGroup.eq.mp e
    have b' : x*(x⁻¹*z) ∈ O := ks a'
    simpa using b'
  refine ⟨z,zo,y,?_,w,rfl⟩
  rw [(hd _ _).mp hy]
  exact big.trans (Nat.le_mul_of_pos_left _ hm)
