import Conjectures.TriangleLogSaving.Gh08.PackNum
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AreaH

private def evalP (t : Σ _ : ℕ, Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, ℕ × ℕ :=
  ⟨t.1*(t.2.1*t.2.2.1)+t.2.2.2,t.1,t.2.1*t.2.2.1⟩

private theorem leastP {r v : ℕ} (hr : r.Prime) (hv : v.Prime) (hle : r ≤ v) :
    (r*v).minFac = r := by
  have hm := Nat.minFac_prime (n := r*v) (by have := hr.two_le; have := hv.two_le; nlinarith)
  refine le_antisymm (Nat.minFac_le_of_dvd hr.two_le (dvd_mul_right r v)) ?_
  rcases hm.dvd_mul.mp (Nat.minFac_dvd _) with h | h
  · exact ((Nat.prime_dvd_prime_iff_eq hm hr).mp h).ge
  · exact hle.trans ((Nat.prime_dvd_prime_iff_eq hm hv).mp h).ge

private theorem twoP {n p u : ℕ} (h : n < p^3) (hl : p*u < n) (hp : 0 < p)
    (hu : 2 ≤ u) (hm : n < u.minFac^4) (hn : ¬u.Prime) :
    ∃ v : ℕ, u.minFac ≤ v ∧ v.Prime ∧ u.minFac*v = u := by
  let r := u.minFac
  let v := u / r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hv : r ≤ v := Nat.minFac_le_div (by omega) hn
  have eq : r*v = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  refine ⟨v,hv,?_,eq⟩
  have hv2 := hr.two_le.trans hv
  have hr2 := hr.two_le
  by_contra hc
  have hrv : r ≤ v.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (n := v) (by omega)).two_le
    (dvd_trans (Nat.minFac_dvd v) (show v ∣ u by rw [← eq]; exact dvd_mul_left v r))
  have hsq := (Nat.pow_le_pow_left hrv 2).trans (Nat.minFac_sq_le_self (by omega) hc)
  have hu3 : r^3 ≤ u := by rw [← eq, pow_succ', Nat.mul_le_mul_left_iff hr.pos]; exact hsq
  change n < r^4 at hm
  rcases le_total r p with hle | hle
  · exact hm.not_ge (calc
      r^4 = r*r^3 := pow_succ' _ _
      _ ≤ p*u := Nat.mul_le_mul hle hu3
      _ ≤ n := hl.le)
  · have h3 := (Nat.pow_le_pow_left hle 3).trans hu3
    have hu' : u ≤ p*u := Nat.le_mul_of_pos_left _ hp
    omega

private theorem intoP {x : ℕ} (hx : 100 ≤ x) (hi j : Bool)
    (t : Σ _ : ℕ, Σ _ : ℕ, ℕ × ℕ)
    (ht : t ∈ units x (leftE hi) (rightE hi) (margin x) j) :
    evalP t ∈ actual x hi j ∧ 0 < t.2.1 ∧
    t.2.1 = if j then (evalP t).2.2.minFac else 1 := by
  rcases t with ⟨p,r,v,w⟩
  simp only [units, mem_sigma, box, mem_filter, mem_product, pool, mem_Icc,
    mul_assoc] at ht
  obtain ⟨hp,hr,⟨⟨⟨hv2,_⟩,hv⟩,⟨⟨_,_⟩,hw⟩⟩,h,h',hl,hh⟩ := ht
  obtain ⟨hp2,ha,hpu,hb⟩ := tightP hi hx h h' hl hp
  have hpp : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
  let n := p*(r*v)+w
  have hprod : p*(r*v) < n := by unfold n; omega
  have hu2 : 2 ≤ r*v := by omega
  have hu : r*v ≤ n := (Nat.le_mul_of_pos_left _ hpp.pos).trans hprod.le
  have key : Odd (r*v) ∧ n < (r*v).minFac^4 ∧
      (if j then ¬(r*v).Prime else (r*v).Prime) ∧ 0 < r ∧
      r = if j then (r*v).minFac else 1 := by
    cases j
    · simp [mults] at hr
      subst r
      simp only [one_mul, Bool.false_eq_true, ite_false, hv.minFac_eq]
      rw [one_mul] at hpu
      exact ⟨hv.odd_of_ne_two (by omega), ha.trans_le
        ((Nat.pow_le_pow_left hpu 3).trans (Nat.pow_le_pow_right hv.pos (by decide : 3 ≤ 4))),
        hv, by decide, trivial⟩
    · change r ∈ splitP x p (margin x) at hr
      obtain ⟨hr2,hm,hle⟩ := tightR hx h h' hpp.pos hl hr
      have hrp : r.Prime := (mem_filter.mp (mem_filter.mp hr).1).2
      rw [leastP hrp hv hle]
      exact ⟨(hrp.odd_of_ne_two (by omega)).mul (hv.odd_of_ne_two (by omega)), hm,
        Nat.not_prime_mul hrp.ne_one hv.ne_one, hrp.pos, rfl⟩
  obtain ⟨ho,hm,hj,hrp,he⟩ := key
  have hw2 : 2 < w := by
    have := Nat.le_mul_of_pos_left (r*v) hpp.pos
    omega
  have evenN : Even n :=
    ((hpp.odd_of_ne_two (by omega)).mul ho).add_odd (hw.odd_of_ne_two hw2.ne')
  refine ⟨?_,hrp,he⟩
  change (⟨n,p,r*v⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ actual x hi j
  simp only [actual, groupP, marks, mem_sigma, mem_filter, mem_product, mem_Ico, mem_Icc]
  exact ⟨⟨⟨h,h'⟩,evenN⟩,⟨⟨⟨hpp.two_le,hpu.trans hu⟩,hu2,hu⟩,hpp,ha,hpu,hl,hh,
    by simpa only [n, Nat.add_sub_cancel_left] using hw,hm⟩,hb,hj⟩

private theorem injP {x : ℕ} (hx : 100 ≤ x) (hi j : Bool) :
    Set.InjOn evalP (units x (leftE hi) (rightE hi) (margin x) j) := by
  rintro ⟨p,r,v,w⟩ ht ⟨q,s,z,b⟩ ht' e
  obtain ⟨_,hr,er⟩ := intoP hx hi j _ ht
  obtain ⟨_,_,es⟩ := intoP hx hi j _ ht'
  rw [e] at er
  have hrs : r = s := er.trans es.symm
  have hpq : p = q := congrArg (fun a => a.2.1) e
  have hu : r*v = s*z := congrArg (fun a => a.2.2) e
  have hn : p*(r*v)+w = q*(s*z)+b := congrArg (fun a => a.1) e
  subst s q
  have hv : v = z := Nat.eq_of_mul_eq_mul_left hr hu
  subst z
  have : w = b := Nat.add_left_cancel hn
  subst b
  rfl

private theorem ontoP {x : ℕ} (hx : 100 ≤ x) (hi j : Bool) :
    Set.SurjOn evalP (units x (leftE hi) (rightE hi) (-margin x) j) (actual x hi j) := by
  rintro ⟨n,p,u⟩ ht
  change (⟨n,p,u⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ actual x hi j at ht
  simp only [actual, groupP, marks, mem_sigma, mem_filter, mem_product, mem_Ico, mem_Icc] at ht
  obtain ⟨⟨⟨h,h'⟩,_⟩,⟨⟨⟨hp2,hpn⟩,hu2,hun⟩,hp,ha,hpu,hl,hh,hw,hm⟩,hb,hj⟩ := ht
  have ht : p*u < n := by omega
  have hs : p^2 ≤ n := by rw [sq]; exact (Nat.mul_le_mul_left p hpu).trans ht.le
  have hpool : ∀ z : ℕ, z.Prime → z ≤ n → z ∈ pool x := by
    intro z hz hzn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hz.two_le, by omega⟩,hz⟩
  have hpl := wideP hi hx h h' (hpool p hp hpn) ha hs hb
  have hk : ∃ r v : ℕ, r ∈ mults x p (-margin x) j ∧ v ∈ pool x ∧ r*v = u := by
    cases j
    · exact ⟨1,u,by simp [mults],hpool u hj hun,one_mul _⟩
    · obtain ⟨v,hv,hvp,he⟩ := twoP ha ht hp.pos hu2 hm hj
      have hr := Nat.minFac_prime (n := u) (by omega)
      have hrs : p*u.minFac^2 ≤ n := by
        exact (Nat.mul_le_mul_left p (Nat.minFac_sq_le_self (by omega) hj)).trans ht.le
      have hrp := hpool _ hr ((Nat.minFac_le (by omega)).trans hun)
      have hvn : v ≤ n := (Nat.le_mul_of_pos_left v hr.pos).trans (he.le.trans hun)
      exact ⟨_,v,wideR hx h h' hp.pos hrp hm hrs,hpool _ hvp hvn,he⟩
  obtain ⟨r,v,hr,hv,he⟩ := hk
  refine ⟨⟨p,r,v,n-p*u⟩,?_,?_⟩
  · change (⟨p,r,v,n-p*u⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ × ℕ) ∈ units _ _ _ _ _
    simp only [units, mem_sigma, box, mem_filter, mem_product, mul_assoc, he,
      Nat.add_sub_of_le ht.le]
    exact ⟨hpl, hr, ⟨hv,hpool _ hw (Nat.sub_le _ _)⟩, h,h',hl,hh⟩
  · simp only [evalP, he, Nat.add_sub_of_le ht.le]

theorem pack : ∀ᶠ x : ℕ in atTop, ∀ hi j : Bool,
    (units x (leftE hi) (rightE hi) (margin x) j).card ≤ (actual x hi j).card ∧
    (actual x hi j).card ≤ (units x (leftE hi) (rightE hi) (-margin x) j).card := by
  filter_upwards [eventually_ge_atTop 100] with x hx hi j
  exact ⟨card_le_card_of_injOn evalP (fun t ht => (intoP hx hi j t ht).1) (injP hx hi j),
    card_le_card_of_surjOn evalP (ontoP hx hi j)⟩

end AreaH
