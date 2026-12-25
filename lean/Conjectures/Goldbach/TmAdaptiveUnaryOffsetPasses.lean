import Mathlib

private lemma scan_eq_iterate {k : ℕ} (f : Fin k → Fin k) (s : Fin k) (n : ℕ) :
    Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) n = f^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg f ih

private lemma nat_rec_add_eq_sum (d : ℕ → ℕ) (u : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun i x => x + d i) u = ∑ i ∈ Finset.range u, d i := by
  induction u with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, ih]

private lemma periodic_of_ge {k : ℕ} (f : Fin k → Fin k) (x : Fin k) {n : ℕ} (hn : k ≤ n) :
    ∃ d : ℕ, 0 < d ∧ f^[d] (f^[n] x) = f^[n] x := by
  have hcard : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun a : Fin (k + 1) => f^[a.val] x) hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm heq.symm (by omega)
  refine ⟨j.val - i.val, by omega, ?_⟩
  have h1 : f^[j.val - i.val] (f^[n] x) = f^[n - i.val] (f^[j.val] x) := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    congr 1; omega
  rw [h1, ← heq, ← Function.iterate_add_apply]
  congr 1; omega

private lemma iterate_dvd_eq {k : ℕ} (f : Fin k → Fin k) (y : Fin k) {d z : ℕ}
    (hd : f^[d] y = y) (hz : d ∣ z) : f^[z] y = y := by
  rcases hz with ⟨c, rfl⟩
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, hd, ih]

private lemma iterate_mem_orbit {k : ℕ} (f : Fin k → Fin k) (y : Fin k) {d : ℕ}
    (hd_pos : 0 < d) (hd : f^[d] y = y) (n : ℕ) :
    f^[n] y ∈ (Finset.range d).image (fun j => f^[j] y) := by
  refine Finset.mem_image.mpr ⟨n % d, Finset.mem_range.mpr (Nat.mod_lt n hd_pos), ?_⟩
  conv_rhs => rw [← Nat.div_add_mod n d]
  rw [add_comm, Function.iterate_add_apply, iterate_dvd_eq f y hd (dvd_mul_right d _)]

private lemma orbit_eq_of_mem_inter {k : ℕ} (f : Fin k → Fin k) {y₁ y₂ : Fin k} {d₁ d₂ : ℕ}
    (h1p : 0 < d₁) (h1 : f^[d₁] y₁ = y₁) (h2p : 0 < d₂) (h2 : f^[d₂] y₂ = y₂)
    {z : Fin k} (hz1 : z ∈ (Finset.range d₁).image (fun j => f^[j] y₁))
    (hz2 : z ∈ (Finset.range d₂).image (fun j => f^[j] y₂)) :
    (Finset.range d₁).image (fun j => f^[j] y₁) = (Finset.range d₂).image (fun j => f^[j] y₂) := by
  rcases Finset.mem_image.mp hz1 with ⟨i₁, hi₁, rfl⟩
  rcases Finset.mem_image.mp hz2 with ⟨i₂, hi₂, heq⟩
  have hmem : ∀ {a b : Fin k} {da db : ℕ} {ia ib : ℕ},
      0 < da → f^[da] a = a → 0 < db → f^[db] b = b → ia < da →
      f^[ia] a = f^[ib] b →
      (Finset.range da).image (fun j => f^[j] a) ⊆ (Finset.range db).image (fun j => f^[j] b) := by
    intro a b da db ia ib hda ha hdb hb hia hab x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    have ha_eq : a = f^[da - ia + ib] b := by
      calc a = f^[da] a := ha.symm
        _ = f^[da - ia] (f^[ia] a) := by
            rw [← Function.iterate_add_apply]; congr 1; omega
        _ = f^[da - ia] (f^[ib] b) := by rw [hab]
        _ = f^[da - ia + ib] b := by rw [← Function.iterate_add_apply]
    rw [ha_eq, ← Function.iterate_add_apply]
    exact iterate_mem_orbit f b hdb hb _
  exact Finset.Subset.antisymm
    (hmem h1p h1 h2p h2 (Finset.mem_range.mp hi₁) heq.symm)
    (hmem h2p h2 h1p h1 (Finset.mem_range.mp hi₂) heq)

private lemma orbit_card_eq_period {k : ℕ} (f : Fin k → Fin k) (y : Fin k)
    (hper : ∃ d : ℕ, 0 < d ∧ f^[d] y = y) :
    let d := Nat.find hper
    ((Finset.range d).image (fun j => f^[j] y)).card = d := by
  classical
  intro d
  have hd_pos : 0 < d := (Nat.find_spec hper).1
  have hd_eq : f^[d] y = y := (Nat.find_spec hper).2
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  by_contra hne
  have haux : ∀ {a b : ℕ}, a < d → b < d → f^[a] y = f^[b] y → a < b → False := by
    intro a b ha hb hab hlt
    have hsmaller : f^[d - (b - a)] y = y := by
      calc f^[d - (b - a)] y = f^[d - b] (f^[a] y) := by
              rw [← Function.iterate_add_apply]; congr 1; omega
        _ = f^[d - b] (f^[b] y) := by rw [hab]
        _ = f^[d] y := by rw [← Function.iterate_add_apply]; congr 1; omega
        _ = y := hd_eq
    exact Nat.find_min hper (by omega : d - (b - a) < d) ⟨by omega, hsmaller⟩
  change f^[i] y = f^[j] y at hij
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux hi hj hij hlt
  · exact haux hj hi hij.symm hgt

private lemma exists_prefix_sum {u : ℕ} (d : ℕ → ℕ) (i : ℕ) (hi : i < u) (pos : ℕ) (hpos : pos < d i) :
    (∑ j ∈ Finset.range i, d j) + pos < ∑ j ∈ Finset.range u, d j := by
  have hle : i + 1 ≤ u := hi
  calc (∑ j ∈ Finset.range i, d j) + pos
      < (∑ j ∈ Finset.range i, d j) + d i := by omega
    _ = ∑ j ∈ Finset.range (i + 1), d j := (Finset.sum_range_succ d i).symm
    _ ≤ ∑ j ∈ Finset.range u, d j := Finset.sum_le_sum_of_subset (Finset.range_mono hle)

private lemma dvd_of_gcd_dvd_all {m u : ℕ} (d : ℕ → ℕ) (hm : 2 ≤ m)
    (hdiv : ∀ z : ℕ, (∀ i : ℕ, i < u → d i ∣ z) → m ∣ z)
    {z : ℕ} (hz : ∀ i : ℕ, i < u → Nat.gcd (d i) m ∣ z) : m ∣ z := by
  have hpos_m : 0 < m := by omega
  let L := (Finset.range u).lcm d
  have hm_dvd_L : m ∣ L := hdiv L (fun i hi => Finset.dvd_lcm (Finset.mem_range.mpr hi))
  by_cases hL0 : L = 0
  · rw [hL0] at hm_dvd_L
    have : ∃ i ∈ Finset.range u, d i = 0 := by
      by_contra h
      push Not at h
      have hne0 : (Finset.range u).lcm d ≠ 0 := by
        intro hzero
        rcases Finset.lcm_eq_zero_iff.mp hzero with ⟨i, hi, hdi⟩
        exact h i hi hdi
      exact hne0 hL0
    rcases this with ⟨i, hi, hdi⟩
    have := hz i (Finset.mem_range.mp hi)
    rwa [hdi, Nat.gcd_zero_left] at this
  by_cases hz0 : z = 0
  · simp [hz0]
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe_m
  by_cases he0 : e = 0
  · simp [he0]
  have hpe_L : p ^ e ∣ L := dvd_trans hpe_m hm_dvd_L
  have hex : ∃ i ∈ Finset.range u, p ^ e ∣ d i := by
    by_contra h
    push Not at h
    have hdvd_fact : ∀ i ∈ Finset.range u, (d i).factorization p < e := by
      intro i hi
      by_cases hdi : d i = 0
      · exfalso; exact hL0 (Finset.lcm_eq_zero_iff.mpr ⟨i, hi, hdi⟩)
      by_contra hge
      exact h i hi (dvd_trans (Nat.pow_dvd_pow p (by omega : e ≤ (d i).factorization p))
        (Nat.ordProj_dvd (d i) p))
    have hL_fact : L.factorization p < e := by
      have : L.factorization p = (Finset.range u).sup (fun i => (d i).factorization p) := by
        have haux : ∀ n : ℕ, (Finset.range n).lcm d ≠ 0 →
            ((Finset.range n).lcm d).factorization p =
              (Finset.range n).sup (fun i => (d i).factorization p) := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ n ih =>
            intro hne
            have hln : (Finset.range n).lcm d ≠ 0 := by
              intro h0
              apply hne
              rw [Finset.range_add_one, Finset.lcm_insert, h0]
              exact Nat.lcm_zero_right (d n)
            have hdn : d n ≠ 0 := by
              intro h0
              apply hne
              rw [Finset.range_add_one, Finset.lcm_insert, h0]
              exact Nat.lcm_zero_left ((Finset.range n).lcm d)
            rw [Finset.range_add_one, Finset.lcm_insert]
            change (Nat.lcm (d n) ((Finset.range n).lcm d)).factorization p = _
            rw [Nat.factorization_lcm hdn hln, Finset.sup_insert, Finsupp.sup_apply, ih hln]
        exact haux u hL0
      rw [this, Finset.sup_lt_iff (by omega : 0 < e)]
      exact hdvd_fact
    have hge_L : e ≤ L.factorization p := by
      exact (hp.pow_dvd_iff_le_factorization hL0).mp hpe_L
    omega
  rcases hex with ⟨i, hi, hpe_di⟩
  exact dvd_trans (Nat.dvd_gcd hpe_di hpe_m) (hz i (Finset.mem_range.mp hi))

theorem Conjectures.Goldbach.TmAdaptiveUnaryOffsetPasses : (by
  exact
    ∀ m k r : ℕ, 2 ≤ m → 1 ≤ r →
      let scan := fun (f : Fin k → Fin k) (s : Fin k) (n : ℕ) =>
        Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) n
      (∃ (f : Fin k → Fin k) (s : Fin k) (g : Fin k → Bool → Sum Bool (Fin k)),
        ∀ (n : ℕ) (b : Bool), ∃ (t : ℕ) (q : ℕ → Fin k),
          t < r ∧ q 0 = s ∧
          (∀ i : ℕ, i < t → g (scan f (q i) n) b = Sum.inr (q (i+1))) ∧
          g (scan f (q t) n) b = Sum.inl (decide (m ∣ n + (if b then 1 else 0)))) ↔
      (∃ (u : ℕ) (d : ℕ → ℕ), 1 ≤ u ∧ u ≤ r ∧
        (∀ i : ℕ, i < u → 0 < d i) ∧
        Nat.rec (motive := fun _ => ℕ) 0 (fun i x => x + d i) u ≤ k ∧
        (∀ z : ℕ, (∀ i : ℕ, i < u → d i ∣ z) → m ∣ z))) := by
  classical
  intro m k r hm hr scan
  constructor
  · rintro ⟨f, s, g, hacc⟩
    let n₀ := k * m
    have hn₀_ge : k ≤ n₀ := Nat.le_mul_of_pos_right k (by omega)
    have hn₀_dvd : m ∣ n₀ := dvd_mul_left m k
    obtain ⟨t, q, htr, hq0, hstep, hhalt⟩ := hacc n₀ false
    have hper : ∀ i : ℕ, ∃ d : ℕ, 0 < d ∧ f^[d] (f^[n₀] (q i)) = f^[n₀] (q i) :=
      fun i => periodic_of_ge f (q i) hn₀_ge
    let orb : ℕ → Finset (Fin k) := fun i =>
      (Finset.range (Nat.find (hper i))).image (fun j => f^[j] (f^[n₀] (q i)))
    let S : Finset (Finset (Fin k)) := (Finset.range (t + 1)).image orb
    have hS_pos : 1 ≤ S.card := by
      exact Finset.card_pos.mpr ⟨orb 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
    have hS_le : S.card ≤ r := by
      calc S.card ≤ (Finset.range (t + 1)).card := Finset.card_image_le
        _ = t + 1 := Finset.card_range _
        _ ≤ r := htr
    let L := S.toList
    have hL_len : L.length = S.card := Finset.length_toList S
    let d : ℕ → ℕ := fun i => if h : i < L.length then (L.get ⟨i, h⟩).card else 0
    refine ⟨S.card, d, hS_pos, hS_le, ?_, ?_, ?_⟩
    · intro i hi
      have hlen : i < L.length := by omega
      simp only [d, hlen, ↓reduceDIte]
      have hmemS : L.get ⟨i, hlen⟩ ∈ S := (Finset.mem_toList).mp (List.get_mem L ⟨i, hlen⟩)
      rcases Finset.mem_image.mp hmemS with ⟨j, _, hj⟩
      rw [← hj]
      refine Finset.card_pos.mpr ⟨f^[n₀] (q j), Finset.mem_image.mpr ⟨0, ?_, rfl⟩⟩
      exact Finset.mem_range.mpr (Nat.find_spec (hper j)).1
    · rw [nat_rec_add_eq_sum]
      have hsum_eq : ∑ i ∈ Finset.range S.card, d i = ∑ O ∈ S, O.card := by
        have h1 : ∑ i ∈ Finset.range S.card, d i = ∑ i : Fin L.length, (L.get i).card := by
          rw [← hL_len, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [d, i.isLt]
        have h2 : ∑ i : Fin L.length, (L.get i).card = (L.map Finset.card).sum := by
          conv_rhs => rw [← List.ofFn_get L]
          rw [List.map_ofFn, List.sum_ofFn]
          rfl
        have h3 : (L.map Finset.card).sum = ∑ O ∈ S, O.card := by
          rw [Finset.sum_eq_multiset_sum]
          change (L.map Finset.card).sum = (S.val.map Finset.card).sum
          rw [show L.map Finset.card = (S.toList).map Finset.card from rfl]
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        exact h1.trans (h2.trans h3)
      rw [hsum_eq]
      have hdisj : (S : Set (Finset (Fin k))).PairwiseDisjoint id := by
        intro O₁ hO₁ O₂ hO₂ hne
        change Disjoint O₁ O₂
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        rcases Finset.mem_image.mp hO₁ with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hO₂ with ⟨i₂, _, rfl⟩
        exact hne (orbit_eq_of_mem_inter f
          (Nat.find_spec (hper i₁)).1 (Nat.find_spec (hper i₁)).2
          (Nat.find_spec (hper i₂)).1 (Nat.find_spec (hper i₂)).2
          hz₁ hz₂)
      calc ∑ O ∈ S, O.card
          = (S.biUnion id).card := (Finset.card_biUnion hdisj).symm
        _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
        _ = k := Fintype.card_fin k
    · intro z hz
      have hfix : ∀ i : ℕ, i ≤ t → f^[n₀ + z] (q i) = f^[n₀] (q i) := by
        intro i hi
        have hmemS : orb i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
        have hmemL : orb i ∈ L := Finset.mem_toList.mpr hmemS
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmemL
        have hidx_lt : idx.val < S.card := by rw [← hL_len]; exact idx.isLt
        have hd_dvd : (orb i).card ∣ z := by
          have := hz idx.val hidx_lt
          simp only [d, idx.isLt, ↓reduceDIte, hidx] at this
          exact this
        have hcard_eq : (orb i).card = Nat.find (hper i) := orbit_card_eq_period f _ (hper i)
        rw [hcard_eq] at hd_dvd
        rw [add_comm, Function.iterate_add_apply]
        exact iterate_dvd_eq f _ (Nat.find_spec (hper i)).2 hd_dvd
      obtain ⟨t', q', ht'r, hq'0, hstep', hhalt'⟩ := hacc (n₀ + z) false
      have hqq : ∀ i : ℕ, i ≤ min t t' → q' i = q i := by
        intro i hi
        induction i with
        | zero => rw [hq'0, hq0]
        | succ i ih =>
          have ih' := ih (by omega)
          have h1 := hstep' i (by omega)
          have h2 := hstep i (by omega)
          simp only [scan, scan_eq_iterate] at h1 h2
          rw [ih', hfix i (by omega), h2] at h1
          exact (Sum.inr.inj h1).symm
      have htt' : t' = t := by
        by_contra hne
        by_cases hlt : t < t'
        · have hqeq := hqq t (by omega)
          have h1 := hstep' t hlt
          simp only [scan, scan_eq_iterate] at h1 hhalt
          rw [hqeq, hfix t (le_refl t), hhalt] at h1
          exact absurd h1 (by simp)
        · have hlt' : t' < t := by omega
          have hqeq := hqq t' (by omega)
          have h2 := hstep t' hlt'
          simp only [scan, scan_eq_iterate] at h2 hhalt'
          rw [hqeq, hfix t' (by omega), h2] at hhalt'
          exact absurd hhalt' (by simp)
      have hqt := hqq t (by omega)
      simp only [scan, scan_eq_iterate] at hhalt hhalt'
      rw [htt', hqt, hfix t (le_refl t), hhalt] at hhalt'
      have hdec : decide (m ∣ n₀ + z + 0) = decide (m ∣ n₀ + 0) := by
        simpa using (Sum.inl.inj hhalt').symm
      have hm_n0z : m ∣ n₀ + z := by
        have htrue : decide (m ∣ n₀ + 0) = true := by simpa using hn₀_dvd
        rw [htrue] at hdec
        simpa using of_decide_eq_true hdec
      exact (Nat.dvd_add_right hn₀_dvd).mp hm_n0z
  · rintro ⟨u, d, hu1, hur, hd_pos, hsum_le, hdiv⟩
    rw [nat_rec_add_eq_sum] at hsum_le
    let e : ℕ → ℕ := fun i => Nat.gcd (d i) m
    have he_dvd_d : ∀ i : ℕ, e i ∣ d i := fun i => Nat.gcd_dvd_left _ _
    have he_dvd_m : ∀ i : ℕ, e i ∣ m := fun i => Nat.gcd_dvd_right _ _
    have hsum_pos : 0 < ∑ i ∈ Finset.range u, d i := by
      have : 0 < d 0 := hd_pos 0 (by omega)
      have hle : d 0 ≤ ∑ i ∈ Finset.range u, d i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      omega
    have hk_pos : 0 < k := lt_of_lt_of_le hsum_pos hsum_le
    let pref : ℕ → ℕ := fun i => ∑ j ∈ Finset.range i, d j
    let s : Fin k := ⟨0, hk_pos⟩
    let mkState : ∀ i : ℕ, i < u → ℕ → Fin k := fun i hi pos =>
      ⟨pref i + pos % d i, lt_of_lt_of_le (exists_prefix_sum d i hi (pos % d i)
        (Nat.mod_lt _ (hd_pos i hi))) hsum_le⟩
    let f : Fin k → Fin k := fun x =>
      if h : ∃ i : ℕ, i < u ∧ pref i ≤ x.val ∧ x.val < pref i + d i then
        let i := Classical.choose h
        have hi := Classical.choose_spec h
        mkState i hi.1 (x.val - pref i + 1)
      else x
    have hpref_mono : ∀ {i j : ℕ}, i ≤ j → pref i ≤ pref j := fun hij =>
      Finset.sum_le_sum_of_subset (Finset.range_mono hij)
    have huniq_block : ∀ {i j : ℕ} {x : ℕ}, i < u → j < u →
        pref i ≤ x → x < pref i + d i → pref j ≤ x → x < pref j + d j → i = j := by
      intro i j x hi hj h1 h2 h3 h4
      by_contra hne
      wlog hlt : i < j generalizing i j
      · exact this hj hi h3 h4 h1 h2 (Ne.symm hne) (by omega)
      have : pref i + d i ≤ pref j := by
        rw [show pref i + d i = pref (i + 1) from (Finset.sum_range_succ d i).symm]
        exact hpref_mono hlt
      omega
    have hf_mk : ∀ (i : ℕ) (hi : i < u) (pos : ℕ),
        f (mkState i hi pos) = mkState i hi (pos + 1) := by
      intro i hi pos
      have hex : ∃ j : ℕ, j < u ∧ pref j ≤ (mkState i hi pos).val ∧
          (mkState i hi pos).val < pref j + d j := by
        refine ⟨i, hi, Nat.le_add_right _ _, ?_⟩
        exact Nat.add_lt_add_left (Nat.mod_lt _ (hd_pos i hi)) _
      simp only [f, hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      have hij : Classical.choose hex = i :=
        huniq_block hspec.1 hi hspec.2.1 hspec.2.2 (Nat.le_add_right _ _)
          (Nat.add_lt_add_left (Nat.mod_lt _ (hd_pos i hi)) _)
      apply Fin.ext
      change pref (Classical.choose hex) + ((mkState i hi pos).val - pref (Classical.choose hex) + 1) % d (Classical.choose hex) =
          pref i + (pos + 1) % d i
      rw [hij]
      congr 1
      change (pref i + pos % d i - pref i + 1) % d i = (pos + 1) % d i
      rw [Nat.add_sub_cancel_left, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hscan_mk : ∀ (i : ℕ) (hi : i < u) (n : ℕ),
        scan f (mkState i hi 0) n = mkState i hi n := by
      intro i hi n
      induction n with
      | zero => simp [scan]
      | succ n ih =>
        show f (scan f (mkState i hi 0) n) = mkState i hi (n + 1)
        rw [ih, hf_mk i hi n]
    let g : Fin k → Bool → Sum Bool (Fin k) := fun x b =>
      if h : ∃ i : ℕ, i < u ∧ pref i ≤ x.val ∧ x.val < pref i + d i then
        let i := Classical.choose h
        let pos := x.val - pref i
        if e i ∣ pos + (if b then 1 else 0) then
          if hnext : i + 1 < u then
            Sum.inr (mkState (i + 1) hnext 0)
          else
            Sum.inl true
        else
          Sum.inl false
      else
        Sum.inl false
    have hg_mk : ∀ (i : ℕ) (hi : i < u) (n : ℕ) (b : Bool),
        g (mkState i hi n) b =
          if e i ∣ n + (if b then 1 else 0) then
            if hnext : i + 1 < u then Sum.inr (mkState (i + 1) hnext 0) else Sum.inl true
          else Sum.inl false := by
      intro i hi n b
      have hex : ∃ j : ℕ, j < u ∧ pref j ≤ (mkState i hi n).val ∧
          (mkState i hi n).val < pref j + d j := by
        refine ⟨i, hi, Nat.le_add_right _ _, ?_⟩
        exact Nat.add_lt_add_left (Nat.mod_lt _ (hd_pos i hi)) _
      simp only [g, hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      have hij : Classical.choose hex = i :=
        huniq_block hspec.1 hi hspec.2.1 hspec.2.2 (Nat.le_add_right _ _)
          (Nat.add_lt_add_left (Nat.mod_lt _ (hd_pos i hi)) _)
      have hsub : (mkState i hi n).val - pref i = n % d i := by
        simp [mkState]
      rw [hij, hsub]
      have hdvd_iff : (e i ∣ n % d i + (if b then 1 else 0)) ↔ (e i ∣ n + (if b then 1 else 0)) := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
        have hmod : (n % d i) % e i = n % e i := Nat.mod_mod_of_dvd n (he_dvd_d i)
        rw [Nat.add_mod, hmod, ← Nat.add_mod]
      simp [hdvd_iff]
    refine ⟨f, s, g, ?_⟩
    intro n b
    let N := n + (if b then 1 else 0)
    have hs_eq : s = mkState 0 (by omega) 0 := by
      ext; simp [s, mkState, pref]
    by_cases hall : ∀ i : ℕ, i < u → e i ∣ N
    · refine ⟨u - 1, fun i => if h : i < u then mkState i h 0 else s, by omega, ?_, ?_, ?_⟩
      · simp [hs_eq, show (0 : ℕ) < u by omega]
      · intro i hi
        have hi_lt : i < u := by omega
        have hi1_lt : i + 1 < u := by omega
        simp only [hi_lt, hi1_lt, ↓reduceDIte, hscan_mk i hi_lt n, hg_mk i hi_lt n b,
          show e i ∣ n + (if b then 1 else 0) from hall i hi_lt, ↓reduceIte]
      · have ht_lt : u - 1 < u := by omega
        have ht1 : ¬ (u - 1 + 1 < u) := by omega
        simp only [ht_lt, ↓reduceDIte, hscan_mk (u - 1) ht_lt n, hg_mk (u - 1) ht_lt n b,
          show e (u - 1) ∣ n + (if b then 1 else 0) from hall (u - 1) ht_lt, ↓reduceIte, ht1]
        have hmN : m ∣ N := dvd_of_gcd_dvd_all d hm hdiv hall
        simp [N] at hmN ⊢
        exact hmN
    · push Not at hall
      let t := Nat.find hall
      have ht_lt : t < u := (Nat.find_spec hall).1
      have ht_ndvd : ¬ (e t ∣ N) := (Nat.find_spec hall).2
      refine ⟨t, fun i => if h : i < u then mkState i h 0 else s, by omega, ?_, ?_, ?_⟩
      · simp [hs_eq, show (0 : ℕ) < u by omega]
      · intro i hi
        have hi_lt : i < u := by omega
        have hi1_lt : i + 1 < u := by omega
        have hi_dvd : e i ∣ N := by
          by_contra hnd
          exact Nat.find_min hall hi ⟨hi_lt, hnd⟩
        simp only [hi_lt, hi1_lt, ↓reduceDIte, hscan_mk i hi_lt n, hg_mk i hi_lt n b,
          show e i ∣ n + (if b then 1 else 0) from hi_dvd, ↓reduceIte]
      · simp only [ht_lt, ↓reduceDIte, hscan_mk t ht_lt n, hg_mk t ht_lt n b,
          show ¬ (e t ∣ n + (if b then 1 else 0)) from ht_ndvd, ↓reduceIte]
        have hnm : ¬ (m ∣ N) := fun hmN => ht_ndvd (dvd_trans (he_dvd_m t) hmN)
        simp [N] at hnm ⊢
        exact hnm
