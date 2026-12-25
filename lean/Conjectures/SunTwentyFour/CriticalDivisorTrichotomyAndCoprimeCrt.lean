import Mathlib
import Conjectures.Goldbach.DivisorCountSubpower
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.FamilyProof

/- The squarefree kernel induction below refines the primitive-root splitting
   in SunLow.good_kernel (Goldbach-proofs, SunTwentyFour/
   LowDenominatorPruningAndShellAssembly/Kernel.lean, revision e8736b263b45).
   It keeps both coordinates in the common gcd before summing the second moment.
   The prime estimate is supplied by the imported family proof. -/
noncomputable section
open Finset
namespace SunWindow

/- Divisor alternatives and the two examples -/
def lg (X : ℝ) (d : ℕ) := Real.log (d : ℝ) / Real.log X

lemma lg_mul (X : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    lg X (a * b) = lg X a + lg X b := by
  unfold lg
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]

lemma lg_le {X r : ℝ} (hx : 1 < X) {a : ℕ} (ha : 0 < a) :
    lg X a ≤ r ↔ (a : ℝ) ≤ X ^ r := by
  have hp : 0 < X := by linarith
  rw [lg, div_le_iff₀ (Real.log_pos hx), ← Real.log_le_log_iff (by positivity : (0:ℝ) < a)
    (by positivity : 0 < X ^ r), Real.log_rpow hp]

lemma lg_factor (X : ℝ) {d a : ℕ} (hd : 0 < d) (had : a ∣ d) :
    ∃ b : ℕ, d = a * b ∧ b ∣ d ∧ lg X d = lg X a + lg X b := by
  obtain ⟨b,rfl⟩ := had
  exact ⟨b, rfl, dvd_mul_left _ _, lg_mul X (Nat.pos_of_mul_pos_right hd)
    (Nat.pos_of_mul_pos_left hd)⟩

lemma crossing {X : ℝ} {d : ℕ} (hd : 0 < d) (hs : Squarefree d)
    {y κ : ℝ} (hy : 0 < y) (hκ : κ < y) (hdy : y ≤ lg X d)
    (hbound : ∀ p : ℕ, p.Prime → p ∣ d → lg X p ≤ lg X d - y)
    (hbig : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ d → q ∣ d →
      2*y-κ < lg X p → 2*y-κ < lg X q → p = q)
    (hgap : ∀ n : ℕ, n ∣ d → y ≤ lg X n → 2*y-κ < lg X n) :
    ∃ V p S : ℕ, p.Prime ∧ d = V * p * S ∧ y - κ < lg X V ∧ lg X V < y ∧
      y - κ < lg X p ∧ lg X p < y ∧ lg X d - 2*y < lg X S ∧ lg X S < lg X d - 2*y + κ := by
  classical
  let Good (m : ℕ) := m ∣ d ∧ y ≤ lg X m ∧ ∀ p : ℕ, p.Prime → p ∣ m → lg X p < y
  have hex : ∃ m, Good m := by
    by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ y ≤ lg X p
    · obtain ⟨p,hp,hpd,hpy⟩ := h
      obtain ⟨m,hpm,hmd,hm⟩ := lg_factor X hd hpd
      refine ⟨m, hmd, by linarith [hbound p hp hpd], ?_⟩
      intro q hq hqm
      by_contra! hqy
      have hqd := dvd_trans hqm hmd
      have he := hbig p q hp hq hpd hqd (hgap p hpd hpy) (hgap q hqd hqy)
      subst q
      apply hp.not_isUnit
      apply hs p
      rw [hpm]
      exact mul_dvd_mul_left _ hqm
    · exact ⟨d,dvd_refl _,hdy,fun p hp hpd => lt_of_not_ge fun hpy =>
        h ⟨p,hp,hpd,hpy⟩⟩
  let m := Nat.find hex
  obtain ⟨hmd,hmy,hsmall⟩ : Good m := Nat.find_spec hex
  have hm := Nat.pos_of_dvd_of_pos hmd hd
  have hmn : m ≠ 1 := by
    intro h
    have he : lg X m = 0 := by simp [h,lg]
    linarith
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hmn
  have hpm : p ∣ m := Nat.minFac_dvd _
  obtain ⟨V,hV,hVm,hVlog⟩ := lg_factor X hm hpm
  have hVpos := Nat.pos_of_dvd_of_pos hVm hm
  have hVm' : V < m := by
    rw [hV]
    exact lt_mul_of_one_lt_left hVpos hp.one_lt
  have hl : lg X V < y := by
    by_contra! h
    have hg : Good V := ⟨dvd_trans hVm hmd,h,
      fun q hq hqV => hsmall q hq (dvd_trans hqV hVm)⟩
    exact hVm'.not_ge (Nat.find_min' hex hg)
  obtain ⟨S,hS,_,hSlog⟩ := lg_factor X hd hmd
  have hp' := hsmall p hp hpm
  have h' := hgap m hmd hmy
  refine ⟨V,p,S,hp,by rw [mul_comm V p, ← hV, ← hS],?_,hl,?_,hp',?_,?_⟩ <;> linarith

theorem tri : (∀ (X κ : ℝ) (d : ℕ),
      1 < X → 1 ≤ d → Squarefree d →
      let α : ℝ := Real.log (d : ℝ) / Real.log X
      let t : ℝ := 3 * α - 1
      let u : ℝ := 2 * α - (1 : ℝ) / 2
      let y : ℝ := (1 : ℝ) / 2 - α
      (1 : ℝ) / 3 < α → α < (1 : ℝ) / 2 → 0 < κ → κ < y →
      (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ X ^ u) →
      (∀ p q : ℕ, p.Prime → q.Prime → p ∣ d → q ∣ d → p ≠ q →
        (p : ℝ) * (q : ℝ) ^ 2 ≤ X ^ (3 - 6 * α - 3 * κ)) →
      ((¬ ∃ e : ℕ, e ∣ d ∧ t + κ ≤ Real.log (e : ℝ) / Real.log X ∧
          Real.log (e : ℝ) / Real.log X ≤ u) ↔
       (¬ ∃ e : ℕ, e ∣ d ∧ y ≤ Real.log (e : ℝ) / Real.log X ∧
          Real.log (e : ℝ) / Real.log X ≤ 2 * y - κ)) ∧
      ((¬ ∃ e : ℕ, e ∣ d ∧ t + κ ≤ Real.log (e : ℝ) / Real.log X ∧
          Real.log (e : ℝ) / Real.log X ≤ u) →
        (d.primeFactors.filter (fun p : ℕ => X ^ (2 * y - κ) < (p : ℝ))).card ≤ 1 ∧
        ∃ (V p S : ℕ), p.Prime ∧ d = V * p * S ∧
          y - κ < Real.log (V : ℝ) / Real.log X ∧ Real.log (V : ℝ) / Real.log X < y ∧
          y - κ < Real.log (p : ℝ) / Real.log X ∧ Real.log (p : ℝ) / Real.log X < y ∧
          t < Real.log (S : ℝ) / Real.log X ∧ Real.log (S : ℝ) / Real.log X < t + κ)) := by
  intro X κ d hx hd hs α t u y ha hα hk hk' hc hpair
  have hd0 : 0 < d := hd
  have hdα : lg X d = α := rfl
  have hy0 : y = 1/2-α := rfl
  have ht : t = α - 2*y := by dsimp [t,y]; ring
  have hu : u = α - y := by dsimp [u,y]; ring
  have hy : 0 < y := by linarith
  have dual :
      (¬ ∃ e : ℕ, e ∣ d ∧ t + κ ≤ lg X e ∧ lg X e ≤ u) ↔
      (¬ ∃ e : ℕ, e ∣ d ∧ y ≤ lg X e ∧ lg X e ≤ 2*y - κ) := by
    constructor
    · rintro h ⟨e,he,h1,h2⟩
      obtain ⟨f,_,hf,hf'⟩ := lg_factor X hd0 he
      exact h ⟨f,hf,by linarith,by linarith⟩
    · rintro h ⟨e,he,h1,h2⟩
      obtain ⟨f,_,hf,hf'⟩ := lg_factor X hd0 he
      exact h ⟨f,hf,by linarith,by linarith⟩
  refine ⟨dual, fun h => ?_⟩
  have hgap : ∀ n : ℕ, n ∣ d → y ≤ lg X n → 2*y-κ < lg X n :=
    fun n hn hny => lt_of_not_ge fun h' => dual.mp h ⟨n,hn,hny,h'⟩
  have hbig : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ d → q ∣ d →
      2*y-κ < lg X p → 2*y-κ < lg X q → p = q := by
    intro p q hp hq hpd hqd hp' hq'
    by_contra hne
    have hp0 := hp.pos
    have hq0 := hq.pos
    have hb := hpair p q hp hq hpd hqd hne
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← lg_le hx (by positivity),
      lg_mul X hp0 (by positivity), sq, lg_mul X hq0 hq0] at hb
    linarith
  constructor
  · apply Finset.card_le_one.mpr
    intro p h1 q h2
    obtain ⟨hpd,hp'⟩ := mem_filter.mp h1
    obtain ⟨hqd,hq'⟩ := mem_filter.mp h2
    obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hpd
    obtain ⟨hq,hqd,_⟩ := Nat.mem_primeFactors.mp hqd
    exact hbig p q hp hq hpd hqd
      (lt_of_not_ge fun a => hp'.not_ge ((lg_le hx hp.pos).mp a))
      (lt_of_not_ge fun a => hq'.not_ge ((lg_le hx hq.pos).mp a))
  · have hc' : ∀ p : ℕ, p.Prime → p ∣ d → lg X p ≤ lg X d - y := by
      intro p hp hpd
      rw [hdα, ← hu]
      exact (lg_le hx hp.pos).mpr (hc p hp hpd)
    obtain ⟨V,p,S,hp,hf,h1,h2,h3,h4,h5,h6⟩ :=
      crossing hd0 hs hy hk' (by linarith) hc' hbig hgap
    refine ⟨V,p,S,hp,hf,h1,h2,h3,h4,?_,?_⟩ <;> rw [ht, ← hdα] <;> assumption

open scoped Classical in
/-- The binder inferred by the problem filters a finset of reals. -/
theorem triReal : (∀ (X κ : ℝ) (d : ℕ),
      1 < X → 1 ≤ d → Squarefree d →
      let α : ℝ := Real.log (d : ℝ) / Real.log X
      let t : ℝ := 3 * α - 1
      let u : ℝ := 2 * α - (1 : ℝ) / 2
      let y : ℝ := (1 : ℝ) / 2 - α
      (1 : ℝ) / 3 < α → α < (1 : ℝ) / 2 → 0 < κ → κ < y →
      (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ X ^ u) →
      (∀ p q : ℕ, p.Prime → q.Prime → p ∣ d → q ∣ d → p ≠ q →
        (p : ℝ) * (q : ℝ) ^ 2 ≤ X ^ (3 - 6 * α - 3 * κ)) →
      ((¬ ∃ e : ℕ, e ∣ d ∧ t + κ ≤ Real.log (e : ℝ) / Real.log X ∧
          Real.log (e : ℝ) / Real.log X ≤ u) ↔
       (¬ ∃ e : ℕ, e ∣ d ∧ y ≤ Real.log (e : ℝ) / Real.log X ∧
          Real.log (e : ℝ) / Real.log X ≤ 2 * y - κ)) ∧
      ((¬ ∃ e : ℕ, e ∣ d ∧ t + κ ≤ Real.log (e : ℝ) / Real.log X ∧
          Real.log (e : ℝ) / Real.log X ≤ u) →
        (d.primeFactors.filter (fun p => X ^ (2 * y - κ) < (p : ℝ))).card ≤ 1 ∧
        ∃ (V p S : ℕ), p.Prime ∧ d = V * p * S ∧
          y - κ < Real.log (V : ℝ) / Real.log X ∧ Real.log (V : ℝ) / Real.log X < y ∧
          y - κ < Real.log (p : ℝ) / Real.log X ∧ Real.log (p : ℝ) / Real.log X < y ∧
          t < Real.log (S : ℝ) / Real.log X ∧ Real.log (S : ℝ) / Real.log X < t + κ)) := by
  intro X κ d hx hd hs α t u y ha hα hk hk' hc hpair
  obtain ⟨he,ha⟩ := tri X κ d hx hd hs ha hα hk hk' hc hpair
  refine ⟨he,fun h => ⟨?_,(ha h).2⟩⟩
  have sub := Finset.card_le_one.mp (ha h).1
  apply Finset.card_le_one.mpr
  intro p hp r hr
  have repr (v : ℝ) (hv : v ∈ (d.primeFactors.filter (fun p => X ^ (2*y-κ) < (p : ℝ)))) :
      ∃ b : ℕ, b ∈ d.primeFactors ∧ v = (b:ℝ) ∧ X ^ (2*y-κ) < (b:ℝ) := by
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hv
    simp only [Finset.bind_def,Finset.mem_sup,Finset.pure_def,Finset.mem_singleton] at hm
    obtain ⟨b,hb,hv⟩ := hm
    exact ⟨b,hb,hv,hv ▸ ht⟩
  obtain ⟨b,hb,rfl,hb'⟩ := repr p hp
  obtain ⟨c,hc,rfl,hc'⟩ := repr r hr
  exact congrArg Nat.cast (sub b (Finset.mem_filter.mpr ⟨hb,hb'⟩) c (Finset.mem_filter.mpr ⟨hc,hc'⟩))

lemma div_gap (e : ℕ) (he : e ∣ 2485) : e ≤ 71 ∨ 355 ≤ e := by
  have hp : Nat.Prime 71 := by norm_num
  change e ∣ 71 * 35 at he
  by_cases h : 71 ∣ e
  · obtain ⟨m,rfl⟩ := h
    have hm := Nat.dvd_of_mul_dvd_mul_left hp.pos he
    by_cases g : m ≥ 5
    · omega
    · interval_cases m <;> norm_num at *
  · have hcop := (hp.coprime_iff_not_dvd.mpr h).symm
    have : e ≤ 35 := Nat.le_of_dvd (by decide) (hcop.dvd_of_dvd_mul_left he)
    omega

lemma primes2485 (p : ℕ) (hp : p.Prime) (h : p ∣ 2485) :
    p = 5 ∨ p = 7 ∨ p = 71 := by
  change p ∣ 5 * (7 * 71) at h
  rw [hp.dvd_mul, hp.dvd_mul] at h
  rcases h with h | h | h
  · exact Or.inl (((Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h).resolve_left hp.ne_one)
  · exact Or.inr (Or.inl (((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h).resolve_left hp.ne_one))
  · exact Or.inr (Or.inr (((Nat.dvd_prime (by norm_num : Nat.Prime 71)).mp h).resolve_left hp.ne_one))

lemma log_cmp {a b : ℝ} (ha : 0 < a) {m n : ℕ} (h : a^m < b^n) :
    (m:ℝ) * Real.log a < (n:ℝ) * Real.log b := by
  rw [← Real.log_pow, ← Real.log_pow]
  exact Real.log_lt_log (by positivity) h

theorem witness : (∃ (X : ℝ) (d : ℕ) (κ : ℝ),
      1 < X ∧ 1 ≤ d ∧ Squarefree d ∧
      let α : ℝ := Real.log (d : ℝ) / Real.log X
      (3 : ℝ) / 8 < α ∧ α < (1 : ℝ) / 2 ∧
      0 < κ ∧ κ < (1 : ℝ) / 2 - α ∧
      (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ X ^ (2 * α - (1 : ℝ) / 2)) ∧
      (∀ p q : ℕ, p.Prime → q.Prime → p ∣ d → q ∣ d → p ≠ q →
        (p : ℝ) * (q : ℝ) ^ 2 ≤ X ^ (3 - 6 * α - 3 * κ)) ∧
      ¬ ∃ e : ℕ, e ∣ d ∧
        3 * α - 1 + κ ≤ Real.log (e : ℝ) / Real.log X ∧
        Real.log (e : ℝ) / Real.log X ≤ 2 * α - (1 : ℝ) / 2) := by
  let X : ℝ := (2485:ℝ) ^ ((5:ℝ)/2)
  have hx : 1 < X := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlog : Real.log X = 5/2 * Real.log 2485 := Real.log_rpow (by norm_num) _
  have hα : Real.log (2485:ℝ) / Real.log X = 2/5 := by
    rw [div_eq_iff (Real.log_pos hx).ne', hlog]
    ring
  have hb := log_cmp (by norm_num : (0:ℝ) < 71)
    (by norm_num : (71:ℝ)^20 < 2485^11)
  have hc := log_cmp (by norm_num : (0:ℝ) < 2485)
    (by norm_num : (2485:ℝ)^3 < 355^4)
  have hd := log_cmp (by norm_num : (0:ℝ) < 35287)
    (by norm_num : (35287:ℝ)^20 < 2485^27)
  norm_num only [Nat.cast_ofNat] at hb hc hd
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2485)
  refine ⟨X,2485,1/50,hx,by decide,?_,?_⟩
  · change Squarefree (5 * (7 * 71) : ℕ)
    rw [Nat.squarefree_mul (by decide : Nat.Coprime 5 (7 * 71)),
      Nat.squarefree_mul (by decide : Nat.Coprime 7 71)]
    exact ⟨(by norm_num : Nat.Prime 5).squarefree,
      (by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 71).squarefree⟩
  dsimp only
  rw [Nat.cast_ofNat, hα]
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · intro p hp hpd
    have hp71 : p ≤ 71 := by rcases primes2485 p hp hpd with h|h|h <;> omega
    rw [← lg_le hx hp.pos, lg, div_le_iff₀ (Real.log_pos hx)]
    have h := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < p)
      (by exact_mod_cast hp71 : (p:ℝ) ≤ 71)
    linarith
  · intro p q hp hq hpd hqd hn
    have hm : (p:ℝ) * (q:ℝ)^2 ≤ 35287 := by
      rcases primes2485 p hp hpd with rfl|rfl|rfl <;>
        rcases primes2485 q hq hqd with rfl|rfl|rfl <;> norm_num at *
    refine hm.trans ?_
    rw [← Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos (by linarith : 0 < X) _),
      Real.log_rpow (by linarith : 0 < X)]
    linarith
  · rintro ⟨e,he,h1,h2⟩
    rw [le_div_iff₀ (Real.log_pos hx)] at h1
    rw [div_le_iff₀ (Real.log_pos hx)] at h2
    rcases div_gap e he with h | h
    · have hep := Nat.pos_of_dvd_of_pos he (by decide)
      have := Real.log_le_log (by exact_mod_cast hep : (0:ℝ) < e)
        (by exact_mod_cast h : (e:ℝ) ≤ 71)
      linarith
    · have := Real.log_le_log (by norm_num : (0:ℝ) < 355)
        (by exact_mod_cast h : (355:ℝ) ≤ e)
      linarith

theorem model : (let e1 : ℝ := (205 : ℝ) / 1000
     let e2 : ℝ := (98 : ℝ) / 1000
     let e3 : ℝ := (97 : ℝ) / 1000
     let vec : Fin 3 → ℝ := fun i => match i with | 0 => e1 | 1 => e2 | 2 => e3
     e1 + e2 + e3 = (2 : ℝ) / 5 ∧ (3 : ℝ) / 8 < e1 + e2 + e3 ∧
     ∀ S : Finset (Fin 3), ¬ ((21 : ℝ) / 100 ≤ ∑ i ∈ S, vec i ∧ ∑ i ∈ S, vec i ≤ (3 : ℝ) / 10)) := by
  intro e1 e2 e3 vec
  refine ⟨by norm_num [e1,e2,e3],by norm_num [e1,e2,e3],?_⟩
  intro S
  have hs : ∑ i ∈ S, vec i = ∑ i : Fin 3, if i ∈ S then vec i else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hs, Fin.sum_univ_three]
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;> norm_num [h0,h1,h2,vec,e1,e2,e3]

/- Orthogonality on the finite plane -/
lemma zep {p : ℕ} [NeZero p] (x : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) / (p : ℂ))) = ZMod.stdAddChar x := by
  have h := ZMod.stdAddChar_coe (N := p) (x.val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h
  rw [h, mul_div_assoc]

lemma orth {p : ℕ} [NeZero p] {A : Type} (S : Finset A) (f g : A → ZMod p) :
    (∑ l ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0),
      (∑ x ∈ S, ZMod.stdAddChar (l * f x)) *
        starRingEnd ℂ (∑ y ∈ S, ZMod.stdAddChar (l * g y))) =
    (p : ℂ) * (((S ×ˢ S).filter (fun xy => f xy.1 = g xy.2)).card : ℂ) - (S.card : ℂ)^2 := by
  classical
  let F := fun l : ZMod p => (∑ x ∈ S, ZMod.stdAddChar (l * f x)) *
    starRingEnd ℂ (∑ y ∈ S, ZMod.stdAddChar (l * g y))
  have hchar : 0 < ringChar (ZMod p) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos _
  have hF (l : ZMod p) : F l = ∑ xy ∈ S ×ˢ S,
      ZMod.stdAddChar (l * (f xy.1 - g xy.2)) := by
    unfold F
    rw [map_sum, Finset.sum_product, Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [AddChar.starComp_apply hchar, AddChar.inv_apply, ← AddChar.map_add_eq_mul,
      mul_sub, sub_eq_add_neg]
  have hz : F 0 = (S.card : ℂ)^2 := by simp [F, sq]
  have hall : (∑ l, F l) =
      (p : ℂ) * (((S ×ˢ S).filter (fun xy => f xy.1 = g xy.2)).card : ℂ) := by
    simp_rw [hF]
    rw [Finset.sum_comm]
    simp_rw [fun b => AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p),
      ZMod.card, sub_eq_zero]
    simp only [Nat.cast_ite, Nat.cast_zero]
    rw [← Finset.sum_filter]
    simp [mul_comm]
  have hset : Finset.univ.filter (fun x : ZMod p => x ≠ 0) =
      Finset.univ.erase (0 : ZMod p) := by ext; simp
  rw [hset, ← hall, ← hz]
  exact eq_sub_of_add_eq (Finset.sum_erase_add _ F (mem_univ 0))

theorem incidence : (∀ (p N : ℕ) (hp : p.Prime), Nat.Coprime p (6 * 577 * N) →
      letI : Fact p.Prime := ⟨hp⟩
      ∀ u v : ZMod p × ZMod p,
        let Cp : Finset (ZMod p × ZMod p) :=
          Finset.univ.filter (fun z => z.1 ^ 4 + (z.2 * (z.1 + 6 * z.2)) ^ 2 = (N : ZMod p))
        let ep : ZMod p → ℂ := fun x =>
          Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) / (p : ℂ)))
        let Psi : ZMod p × ZMod p → ℂ := fun w =>
          ∑ z ∈ Cp, ep (w.1 * z.1 + w.2 * z.2)
        (∑ lam ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0),
          Psi (lam * u.1, lam * u.2) * starRingEnd ℂ (Psi (lam * v.1, lam * v.2))) =
        (p : ℂ) * (((Cp ×ˢ Cp).filter
          (fun zz => u.1 * zz.1.1 + u.2 * zz.1.2 = v.1 * zz.2.1 + v.2 * zz.2.2)).card : ℂ) -
          (Cp.card : ℂ) ^ 2) := by
  classical
  intro p N hp _ u v Cp ep Psi
  letI : NeZero p := ⟨hp.ne_zero⟩
  have he : ep = (⇑(ZMod.stdAddChar (N := p))) := funext zep
  have h := orth Cp (fun z => u.1 * z.1 + u.2 * z.2) (fun z => v.1 * z.1 + v.2 * z.2)
  simp only [mul_add, ← mul_assoc] at h
  dsimp only [Psi]
  rw [he]
  exact h

/- Uniform radial mass and rescaling on all nonzero lattice shells -/
abbrev IPlane := ℤ × ℤ
abbrev RPlane := ℝ × ℝ

def size (h : IPlane) : ℝ := max |(h.1 : ℝ)| |(h.2 : ℝ)|
def grid (n : ℕ) : Finset IPlane :=
  Finset.Icc (-(n:ℤ)) (n:ℤ) ×ˢ Finset.Icc (-(n:ℤ)) (n:ℤ)

lemma grid_mem {n : ℕ} {h : IPlane} : h ∈ grid n ↔ size h ≤ n := by
  simp only [grid, Finset.mem_product, Finset.mem_Icc, size, max_le_iff, abs_le]
  norm_cast

lemma grid_mono (n : ℕ) : grid n ⊆ grid (n+1) := by
  intro h hh
  rw [grid_mem] at *
  exact hh.trans (by simp)

lemma grid_card (n : ℕ) : (grid n).card = (2*n+1)^2 := by
  rw [grid, card_product, Int.card_Icc, sq]
  congr 1 <;> omega

lemma grid_shell (n : ℕ) : (grid (n+1) \ grid n).card = 8*(n+1) := by
  rw [Finset.card_sdiff_of_subset (grid_mono n), grid_card, grid_card]
  exact Nat.sub_eq_of_eq_add (by ring)

lemma shell_size {n : ℕ} {h : IPlane} (hh : h ∈ grid (n+1) \ grid n) :
    size h = (n:ℝ)+1 := by
  obtain ⟨hu,hl⟩ := Finset.mem_sdiff.mp hh
  apply le_antisymm
  · simpa using grid_mem.mp hu
  · simp only [grid, mem_product, mem_Icc] at hl
    rw [size, le_max_iff, le_abs, le_abs]
    norm_cast
    omega

lemma cover_grid (S : Finset IPlane) : ∃ n, S ⊆ grid n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (∑ h ∈ S, size h)
  refine ⟨n, fun h hh => grid_mem.mpr ?_⟩
  exact le_trans (Finset.single_le_sum (f:=size) (fun i _ => by
    unfold size; positivity) hh) hn.le

lemma decay_bound (W : SchwartzMap RPlane ℂ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, (1 + ‖x‖)^k * ‖W x‖ ≤ C := by
  let B : ℝ := (2:ℝ)^k * (Finset.Iic ((k,0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) W
  refine ⟨|B|+1,by positivity,fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,0))
    (k := k) (n := 0) le_rfl le_rfl W x
  rw [norm_iteratedFDeriv_zero] at h
  exact h.trans ((le_abs_self B).trans (by linarith))

lemma radial_grid {C H : ℝ} (hc : 0 ≤ C) (hh : 0 < H)
    (w : IPlane → ℝ) (hw : w 0 = 0)
    (hd : ∀ h, (H + size h)^3 * w h ≤ C * H^3) (n : ℕ) :
    ∑ h ∈ grid n, w h ≤ 8*C*H^3 * (1/H - 1/(H+n)) := by
  induction n with
  | zero =>
    have hg : grid 0 = {0} := by simp [grid, Prod.mk_zero_zero]
    simp [hg, hw]
  | succ n ih =>
    have hpos : 0 < H + n := by positivity
    have hs : ∑ h ∈ grid (n+1) \ grid n, w h ≤
        8*C*H^3 * (1/(H+n) - 1/(H+n+1)) := by
      have h1 : ∀ h ∈ grid (n+1) \ grid n, w h ≤ C*H^3 / (H+n+1)^3 := by
        intro h hm
        rw [le_div_iff₀ (by positivity), mul_comm]
        simpa only [shell_size hm, ← add_assoc] using hd h
      refine (sum_le_card_nsmul _ _ _ h1).trans ?_
      rw [grid_shell, nsmul_eq_mul]
      push_cast
      have h2 : ((n:ℝ)+1)/(H+n+1)^3 ≤ 1/(H+n) - 1/(H+n+1) := by
        field_simp
        nlinarith
      calc
        _ = 8*C*H^3 * (((n:ℝ)+1)/(H+n+1)^3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [← Finset.sum_sdiff (grid_mono n), Nat.cast_succ, ← add_assoc H]
    linarith

lemma radial_mass {C H : ℝ} (hc : 0 ≤ C) (hh : 0 < H)
    (w : IPlane → ℝ) (hw : w 0 = 0) (hn : ∀ h, 0 ≤ w h)
    (hd : ∀ h, (H + size h)^3 * w h ≤ C * H^3) (S : Finset IPlane) :
    ∑ h ∈ S, w h ≤ 8*C*H^2 := by
  obtain ⟨n,hS⟩ := cover_grid S
  refine (Finset.sum_le_sum_of_subset_of_nonneg hS (fun h _ _ => hn h)).trans
    ((radial_grid hc hh w hw hd n).trans ?_)
  calc
    _ ≤ 8*C*H^3*(1/H) := by gcongr; exact sub_le_self _ (by positivity)
    _ = _ := by field_simp

def pt (H : ℝ) (h : IPlane) : RPlane := (h.1 / H, h.2 / H)
def mass (W : SchwartzMap RPlane ℂ) (H : ℝ) (h : IPlane) : ℝ :=
  if h = 0 then 0 else ‖W (pt H h)‖

lemma mass_nn (W : SchwartzMap RPlane ℂ) (H : ℝ) (h : IPlane) : 0 ≤ mass W H h := by
  unfold mass
  split <;> positivity

lemma mass_bound (W : SchwartzMap RPlane ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 < H → ∀ S : Finset IPlane, ∑ h ∈ S, mass W H h ≤ C*H^2 := by
  obtain ⟨C,hc,hd⟩ := decay_bound W 3
  refine ⟨8*C,by positivity,fun H hh S => radial_mass hc.le hh _ (by simp [mass])
    (mass_nn W H) (fun h => ?_) S⟩
  rw [mass]
  split
  · rw [mul_zero]; positivity
  have he : H + size h = (1 + ‖pt H h‖) * H := by
    rw [pt, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
      abs_of_pos hh, max_div_div_right hh.le, add_mul, one_mul,
      div_mul_cancel₀ _ hh.ne']
    rfl
  rw [he, mul_pow, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hd _) (by positivity)

def shrink (e : ℕ) (h : IPlane) : IPlane := (h.1 / (e:ℤ), h.2 / (e:ℤ))
def dilate (e : ℕ) (h : IPlane) : IPlane := (h.1 * (e:ℤ), h.2 * (e:ℤ))

lemma undo_shrink {e : ℕ} {h : IPlane} (h1 : (e:ℤ) ∣ h.1) (h2 : (e:ℤ) ∣ h.2) :
    dilate e (shrink e h) = h := by
  simp only [shrink, dilate, Int.ediv_mul_cancel h1, Int.ediv_mul_cancel h2]

lemma scale_mass (W : SchwartzMap RPlane ℂ) (H : ℝ) {e : ℕ} (he : 0 < e) (v : IPlane) :
    mass W H (dilate e v) = mass W (H/e) v := by
  have e0 : (e:ℤ) ≠ 0 := by positivity
  have hz : dilate e v = 0 ↔ v = 0 := by
    simp [dilate, Prod.ext_iff, e0, he.ne']
  have eq : pt H (dilate e v) = pt (H/e) v := by
    simp only [pt, dilate, Int.cast_mul, Int.cast_natCast]
    ext <;> simp [div_div_eq_mul_div]
  simp only [mass, hz, eq]

lemma gcd_mass {W : SchwartzMap RPlane ℂ} {C H : ℝ} (hc : 0 < C) (hh : 0 < H)
    (hw : ∀ U : ℝ, 0 < U → ∀ S : Finset IPlane, ∑ h ∈ S, mass W U h ≤ C*U^2)
    {q : ℕ} (hq : 0 < q) (g : IPlane → ℕ)
    (hg : ∀ h, g h ∣ q ∧ (g h : ℤ) ∣ h.1 ∧ (g h : ℤ) ∣ h.2)
    (S : Finset IPlane) :
    ∑ h ∈ S, mass W H h * (g h : ℝ) ≤ (q.divisors.card:ℝ) * (C*H^2) := by
  have hmem : ∀ h ∈ S, g h ∈ q.divisors :=
    fun h _ => Nat.mem_divisors.mpr ⟨(hg h).1,hq.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmem, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro e he
  have he0 := Nat.pos_of_mem_divisors he
  let T := S.filter (fun h => g h = e)
  have ht (h : IPlane) (hm : h ∈ T) : g h = e := (Finset.mem_filter.mp hm).2
  have hi (h : IPlane) (hm : h ∈ T) : dilate e (shrink e h) = h := by
    rw [← ht h hm]
    exact undo_shrink (hg h).2.1 (hg h).2.2
  have hinj : Set.InjOn (shrink e) (T : Set IPlane) := by
    intro x hx y hy hxy
    exact (hi x hx).symm.trans ((congrArg (dilate e) hxy).trans (hi y hy))
  have hes : (1:ℝ) ≤ e := by exact_mod_cast he0
  calc
    _ = (∑ h ∈ T.image (shrink e), mass W (H/e) h) * e := by
      rw [sum_image hinj, sum_mul]
      refine sum_congr rfl fun h hm => ?_
      rw [ht h hm, ← scale_mass W H he0, hi h hm]
    _ ≤ C*(H/e)^2 * e := mul_le_mul_of_nonneg_right (hw _ (by positivity) _) (by positivity)
    _ = C*H^2/e := by field_simp
    _ ≤ _ := div_le_self (by positivity) hes

/- A squared estimate with a common two-coordinate gcd -/
open SunD SunLow
/-- Both coordinates must vanish at a prime to incur its full loss. -/
lemma refined (hp : PrimeBound) :
    ∃ j : ℕ, ∀ (q N a b : ℕ) (z : ℂ), 0 < q → GoodMod N q → IsPrimitiveRoot z q →
      ‖kernel q N z a b‖^2 ≤ (tau q)^j * (q:ℝ) * ((Nat.gcd a b).gcd q : ℝ) := by
  obtain ⟨j, hp⟩ := hp
  refine ⟨2*j+4, ?_⟩
  intro q N a b z hq hg hz
  induction q using Nat.recOnPrimeCoprime generalizing z with
  | zero => omega
  | prime_pow p e pp =>
    have he : e ≤ 1 := by
      by_contra! h
      have hd : p*p ∣ p^e := by rw [← sq]; exact pow_dvd_pow p h
      exact pp.not_isUnit (hg.1 p hd)
    rcases show e = 0 ∨ e = 1 by omega with rfl|rfl
    · simp only [pow_zero] at *
      have hc : (sol 1 N).card ≤ 1 := by
        simpa using (card_le_card (filter_subset _ _) :
          (sol 1 N).card ≤ (range 1 ×ˢ range 1).card)
      have hn : ‖kernel 1 N z a b‖ ≤ 1 := (kernel_le hz hq N a b).trans (by simpa)
      simpa [tau] using pow_le_pow_left₀ (norm_nonneg _) hn 2
    simp only [pow_one] at *
    have ht : tau p = 2 := by
      unfold tau
      rw [Nat.Prime.divisors pp]
      simp [pp.ne_one.symm]
    rw [ht, pow_add, mul_comm 2 j, pow_mul]
    by_cases hd : p ∣ a ∧ p ∣ b
    · rw [Nat.gcd_eq_right (Nat.dvd_gcd hd.1 hd.2)]
      have hb : ‖kernel p N z a b‖ ≤ 4*(p:ℝ) := (kernel_le hz pp.pos N a b).trans
        (by exact_mod_cast quartic_count pp N)
      refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
      have hj : (1:ℝ) ≤ (2^j)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      calc
        _ = (1:ℝ)*2^4*p*p := by ring
        _ ≤ _ := by gcongr
    · have h1 : (1:ℝ) ≤ (Nat.gcd a b).gcd p := by
        exact_mod_cast Nat.gcd_pos_of_pos_right (Nat.gcd a b) pp.pos
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hp p N pp hg.2 z hz a b hd) 2
      rw [mul_pow,Real.sq_sqrt (by positivity)] at h2
      refine h2.trans ?_
      calc
        _ = ((2:ℝ)^j)^2*1*p*1 := by ring
        _ ≤ _ := by gcongr <;> norm_num
  | coprime u v hu hv huv iu iv =>
    obtain ⟨hfu,hfv⟩ := (Nat.squarefree_mul huv).mp hg.1
    obtain ⟨hcu,hcv⟩ := Nat.coprime_mul_iff_left.mp hg.2
    obtain ⟨s,t,hs,ht,rfl⟩ := root_split huv hz
    have hu' : 0 < u := by omega
    have hv' : 0 < v := by omega
    rw [kernel_mul hu' hv' huv hs.pow_eq_one ht.pow_eq_one, norm_mul, mul_pow]
    have h1 := iu s hu' ⟨hfu,hcu⟩ hs
    have h2 := iv t hv' ⟨hfv,hcv⟩ ht
    refine (mul_le_mul h1 h2 (by positivity) ((sq_nonneg _).trans h1)).trans ?_
    have htau : tau (u*v) = tau u * tau v := by
      unfold tau
      rw [huv.card_divisors_mul,Nat.cast_mul]
    have hgd : (Nat.gcd a b).gcd u * (Nat.gcd a b).gcd v ≤ (Nat.gcd a b).gcd (u*v) := by
      simpa only [Nat.gcd_comm (Nat.gcd a b)] using gcd_pair hu' hv' huv (Nat.gcd a b)
    rw [htau, Nat.cast_mul, mul_pow]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (show (((Nat.gcd a b).gcd u:ℝ)*((Nat.gcd a b).gcd v:ℝ)) ≤
        (Nat.gcd a b).gcd (u*v) by exact_mod_cast hgd)
      (mul_nonneg (mul_nonneg (pow_nonneg (tau_nonneg _) _) (pow_nonneg (tau_nonneg _) _))
        (by positivity)))
    ring

def F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
def F0Z : ℤ → ℤ → ℤ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
def eC : ℝ → ℂ := fun θ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
def Kd : ℕ → ℕ → ℤ × ℤ → ℂ := fun d N h =>
  ((Real.sqrt (d : ℝ) : ℂ)⁻¹) *
    ∑ z ∈ Finset.range d ×ˢ Finset.range d,
      if F0 z.1 z.2 % d = N % d then
        eC ((((h.1 * (z.1 : ℤ) + h.2 * (z.2 : ℤ)) : ℤ) : ℝ) / (d : ℝ))
      else 0
def What : SchwartzMap (ℝ × ℝ) ℂ → ℝ × ℝ → ℂ := fun W ξ =>
  MeasureTheory.integral MeasureTheory.volume
    (fun v : ℝ × ℝ => W v * eC (-(ξ.1 * v.1 + ξ.2 * v.2)))

open SunD SunLow

def rem (q : ℕ) (l : ℤ) := (l : ZMod q).val
def joint (q : ℕ) (h : IPlane) := (Nat.gcd (rem q h.1) (rem q h.2)).gcd q
def unitRoot (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q:ℂ))

lemma char_rem {q : ℕ} [NeZero q] (l : ℤ) :
    eC ((l:ℝ) / q) = unitRoot q ^ rem q l := by
  have he : eC ((l:ℝ) / q) = ZMod.stdAddChar (l : ZMod q) := by
    unfold eC
    rw [ZMod.stdAddChar_coe]
    push_cast
    rw [mul_div_assoc]
  rw [he, ← zep, unitRoot, ← Complex.exp_nat_mul]
  unfold rem
  congr 1
  ring

lemma kd_kernel {q : ℕ} (hq : 0 < q) (N : ℕ) (h : IPlane) :
    Kd q N h = (Real.sqrt (q:ℝ) : ℂ)⁻¹ *
      kernel q N (unitRoot q) (rem q h.1) (rem q h.2) := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hz : IsPrimitiveRoot (unitRoot q) q := Complex.isPrimitiveRoot_exp q hq.ne'
  unfold Kd kernel sol
  rw [Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  change (if F x.1 x.2 % q = N % q then _ else _) = _
  split
  · rw [char_rem]
    apply peq hz.pow_eq_one
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [rem, ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast]
  · rfl

lemma rem_dvd {q e : ℕ} [NeZero q] {l : ℤ} (hd : e ∣ q) (hl : e ∣ rem q l) :
    (e:ℤ) ∣ l := by
  have hr : (q:ℤ) ∣ l - (rem q l : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, rem, ZMod.natCast_zmod_val]
  have hh : (e:ℤ) ∣ l - (rem q l : ℤ) := dvd_trans (by exact_mod_cast hd) hr
  simpa using dvd_add hh (show (e:ℤ) ∣ (rem q l:ℤ) by exact_mod_cast hl)

lemma joint_dvd {q : ℕ} (hq : 0 < q) (h : IPlane) :
    joint q h ∣ q ∧ (joint q h:ℤ) ∣ h.1 ∧ (joint q h:ℤ) ∣ h.2 := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hd : joint q h ∣ q := Nat.gcd_dvd_right _ _
  have hr : joint q h ∣ Nat.gcd (rem q h.1) (rem q h.2) := Nat.gcd_dvd_left _ _
  exact ⟨hd,rem_dvd hd (dvd_trans hr (Nat.gcd_dvd_left _ _)),
    rem_dvd hd (dvd_trans hr (Nat.gcd_dvd_right _ _))⟩

lemma norm_Kd (hp : PrimeBound) :
    ∃ j : ℕ, ∀ q N : ℕ, 0 < q → GoodMod N q →
      ∀ h : IPlane, ‖Kd q N h‖^2 ≤ (tau q)^j * (joint q h : ℝ) := by
  obtain ⟨j,hj⟩ := refined hp
  refine ⟨j, ?_⟩
  intro q N hq hg h
  have hz : IsPrimitiveRoot (unitRoot q) q := Complex.isPrimitiveRoot_exp q hq.ne'
  rw [kd_kernel hq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hj q N (rem q h.1) (rem q h.2) _ hq hg hz)
    (by positivity : (0:ℝ) ≤ (q:ℝ)⁻¹)).trans ?_
  unfold joint
  exact le_of_eq (by field_simp)

lemma goodmod {q N : ℕ} (hs : Squarefree q) (hc : Nat.Coprime q (6 * 577 * N)) :
    GoodMod N q := by
  have ht : Nat.Coprime q 2 := hc.of_dvd_right (by
    refine dvd_trans ?_ (dvd_mul_right (6*577) N)
    decide)
  refine ⟨hs,?_⟩
  rw [show L*N = 2^3 * (6*577*N) by unfold L; ring]
  exact (ht.pow_right 3).mul_right hc

/- Weighted second moment and correlation -/
open SunD SunLow

lemma subpower (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ D q : ℕ, 0 < q → q ≤ 4*D →
      tau q ^ (k+1) ≤ B * (D:ℝ)^ε := by
  let δ := ε / ((k:ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨A,ha,hu⟩ := Conjectures.Goldbach.DivisorCountSubpower δ hd
  refine ⟨A^(k+1) * (4:ℝ)^ε, by positivity, ?_⟩
  intro D q hq hq'
  have hδ : δ * ((k+1:ℕ):ℝ) = ε := by
    unfold δ
    push_cast
    field_simp
  have hb : (q:ℝ) ≤ 4*(D:ℝ) := by exact_mod_cast hq'
  refine (pow_le_pow_left₀ (tau_nonneg q) (hu q hq) (k+1)).trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), hδ, mul_assoc,
    ← Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb hε.le) (by positivity)

/-- A uniform second moment on every finite set of nonzero frequencies. -/
lemma second_moment (hp : PrimeBound) (W : SchwartzMap RPlane ℂ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ D q N : ℕ, 0 < q → q ≤ 4*D → GoodMod N q →
      ∀ H : ℝ, 0 < H → ∀ S : Finset IPlane,
      ∑ h ∈ S, mass W H h * ‖Kd q N h‖^2 ≤ B * (D:ℝ)^ε * H^2 := by
  obtain ⟨j,hj⟩ := norm_Kd hp
  obtain ⟨C,hc,hw⟩ := mass_bound W
  obtain ⟨A,ha,hu⟩ := subpower j ε hε
  refine ⟨A*C, by positivity, ?_⟩
  intro D q N hq hqd hg H hh S
  have ht := tau_nonneg q
  calc
    _ ≤ tau q^j * ∑ h ∈ S, mass W H h * (joint q h:ℝ) := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro h hm
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hj q N hq hg h) (mass_nn _ _ _)
    _ ≤ tau q^j * (tau q * (C * H^2)) :=
      mul_le_mul_of_nonneg_left (gcd_mass hc hh hw hq _ (joint_dvd hq) S) (by positivity)
    _ = tau q^(j+1) * (C*H^2) := by rw [pow_succ (tau q) j,mul_assoc]
    _ ≤ (A * (D:ℝ)^ε) * (C*H^2) := by gcongr; exact hu D q hq hqd
    _ = _ := by ring

def corr (W : SchwartzMap RPlane ℂ) (H : ℝ) (N a b : ℕ) : ℂ :=
  ∑' h : IPlane, if h = 0 then 0 else W (pt H h) * Kd a N h * starRingEnd ℂ (Kd b N h)

lemma corr_bound (hp : PrimeBound) (W : SchwartzMap RPlane ℂ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ D a b N : ℕ,
      0 < a → a ≤ 4*D → GoodMod N a → 0 < b → b ≤ 4*D → GoodMod N b →
      ∀ H : ℝ, 0 < H → ‖corr W H N a b‖ ≤ B * (D:ℝ)^ε * H^2 := by
  obtain ⟨C,hc,hm⟩ := second_moment hp W ε hε
  refine ⟨C+C,by positivity,?_⟩
  intro D a b N ha hda hga hb hdb hgb H hh
  let F : IPlane → ℂ := fun h =>
    if h = 0 then 0 else W (pt H h) * Kd a N h * starRingEnd ℂ (Kd b N h)
  have hsum (S : Finset IPlane) :
      ∑ h ∈ S, ‖F h‖ ≤ (C+C) * (D:ℝ)^ε * H^2 := by
    rw [add_mul,add_mul]
    refine le_trans ?_ (add_le_add (hm D a N ha hda hga H hh S)
      (hm D b N hb hdb hgb H hh S))
    rw [← Finset.sum_add_distrib]
    apply sum_le_sum
    intro h _
    by_cases h0 : h = 0
    · simp [F,h0,mass]
    simp only [F,h0,if_false,mass,norm_mul, RCLike.norm_conj, Complex.norm_conj]
    rw [mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [sq_nonneg (‖Kd a N h‖ - ‖Kd b N h‖), sq_nonneg (‖Kd a N h‖ + ‖Kd b N h‖)]
  have hs := summable_of_sum_le (f := fun h => ‖F h‖) (fun _ => norm_nonneg _) hsum
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le hsum)

/- Row counting and the collision estimate -/
open SunD

lemma row_count {R r G : ℕ} (hr : 0 < r) (hR : 0 < R) (hG : 0 < G) :
    (((Icc R (2*R)).filter (fun j : ℕ => G ≤ Nat.gcd r j)).card : ℝ) ≤
      tau r * (2*R/G : ℝ) := by
  let S := (Icc R (2*R)).filter (fun j : ℕ => G ≤ Nat.gcd r j)
  have hmem : ∀ j ∈ S, r.gcd j ∈ r.divisors :=
    fun j _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hr.ne'⟩
  have hc : (S.card:ℝ) = ∑ j ∈ S, (1:ℝ) := by simp
  rw [hc, ← Finset.sum_fiberwise_of_maps_to hmem, tau, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro e he
  let T := S.filter (fun j => r.gcd j = e)
  have hx (j : ℕ) (hj : j ∈ T) : R ≤ j ∧ j ≤ 2*R ∧ G ≤ e ∧ e ∣ j := by
    obtain ⟨h,heq⟩ := mem_filter.mp hj
    obtain ⟨h,hg⟩ := mem_filter.mp h
    rw [← heq]
    exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,hg,Nat.gcd_dvd_right _ _⟩
  have ht : T.card ≤ (Icc 1 (2*R/G)).card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => j/e)
    · intro j hj
      obtain ⟨h1,h2,h3,h4⟩ := hx j hj
      have he0 : 0 < e := lt_of_lt_of_le hG h3
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) h4) he0,
        (Nat.le_div_iff_mul_le hG).mpr
          ((Nat.mul_le_mul_left _ h3).trans ((Nat.div_mul_le_self _ _).trans h2))⟩
    · intro i hi j hj hij
      have hi' := Nat.div_mul_cancel (hx i hi).2.2.2
      have hj' := Nat.div_mul_cancel (hx j hj).2.2.2
      exact hi'.symm.trans ((congrArg (fun l => l*e) hij).trans hj')
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at ht
  have : T.card * G ≤ 2*R := (Nat.le_div_iff_mul_le hG).mp ht
  rw [sum_const,nsmul_eq_mul,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast this

open SunD SunLow

lemma dyadic {L : ℕ} (hl : 0 < L) (f : ℕ → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (hf : ∀ n ∈ Icc L (2*L), f n ≤ A) : ∑ i ∈ Icc L (2*L), f i ≤ 2*L*A := by
  refine (sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ ha
  have h : (Icc L (2*L)).card ≤ 2*L := by rw [Nat.card_Icc]; omega
  exact_mod_cast h

lemma cutoff_sum {R S G : ℕ} (hR : 0 < R) (hS : 0 < S) (hG : 0 < G)
    (f : ℕ → ℕ → ℕ → ℝ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hdiv : ∀ i ∈ Icc R (2*R), tau i ≤ A)
    (hf : ∀ s ∈ Icc S (2*S), ∀ i ∈ Icc R (2*R), ∀ j ∈ Icc R (2*R),
      f s i j ≤ if G ≤ Nat.gcd i j then B else 0) :
    ∑ s ∈ Icc S (2*S), ∑ i ∈ Icc R (2*R), ∑ j ∈ Icc R (2*R), f s i j ≤
      2*S*(2*R*(A*(2*R/G)*B)) := by
  apply dyadic hS _ (by positivity)
  intro s hs
  apply dyadic hR _ (by positivity)
  intro i hi
  have hi0 := hR.trans_le (mem_Icc.mp hi).1
  refine (Finset.sum_le_sum (hf s hs i hi)).trans ?_
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((row_count hi0 hR hG).trans
    (mul_le_mul_of_nonneg_right (hdiv i hi) (by positivity))) hb

lemma final_scale {P R S G A B ε D H σ : ℝ}
    (hp : 0 < P) (hr : 0 < R) (hs : 0 < S) (hg : 0 < G) (ha : 0 < A) (hb : 0 < B)
    (hd : D = R*S) (hh : H = D/P)
    (hu : σ ≤ 2*S*(2*R*((A*D^ε)*(2*R/G)*(B*D^ε*H^2)))) :
    P^2 / D^((3:ℝ)/2) * Real.sqrt (S*H^2*σ) ≤
      Real.sqrt (8*A*B) * D^((3:ℝ)/2) * G^(-(1:ℝ)/2) * D^ε := by
  have hd' : 0 < D := by rw [hd]; positivity
  have hh' : 0 < H := by rw [hh]; positivity
  let U := 2*S*(2*R*((A*D^ε)*(2*R/G)*(B*D^ε*H^2)))
  have hU : 0 < U := by unfold U; positivity
  have hd2 : (D^((3:ℝ)/2))^2 = D^3 := by
    rw [← Real.rpow_mul_natCast hd'.le]
    norm_num
  have hg2 : (G^(-(1:ℝ)/2))^2 = G⁻¹ := by
    rw [← Real.rpow_mul_natCast hg.le]
    norm_num [Real.rpow_neg hg.le]
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu (by positivity))) (by positivity)) ?_
  change _ * Real.sqrt (S*H^2*U) ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,div_pow,hd2, Real.sq_sqrt (by positivity), mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), hd2,hg2]
  unfold U
  rw [hh,hd]
  apply le_of_eq
  field_simp
  <;> ring

theorem collisions (hp : PrimeBound) : (∀ (Φ : SchwartzMap (ℝ × ℝ) ℂ) (ε : ℝ), 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (N R S0 G : ℕ) (P : ℝ) (a : ℕ → ℕ → ℂ),
          1 ≤ N → 1 ≤ R → 1 ≤ S0 → 1 ≤ G → G ≤ 2 * R → 0 < P →
          (∀ r s : ℕ, ‖a r s‖ ≤ 1) →
          let D : ℕ := R * S0
          let H : ℝ := (D : ℝ) / P
          let Gsum : ℕ → ℕ → ℕ → ℂ := fun r1 r2 s =>
            ∑' h : ℤ × ℤ,
              if h = (0, 0) then 0
              else Φ ((h.1 : ℝ) / H, (h.2 : ℝ) / H) *
                Kd (r1 * s) N h * starRingEnd ℂ (Kd (r2 * s) N h)
          let SigmaG : ℝ :=
            ∑ s ∈ Finset.Icc S0 (2 * S0),
              ∑ r1 ∈ Finset.Icc R (2 * R),
                ∑ r2 ∈ Finset.Icc R (2 * R),
                  if G ≤ Nat.gcd r1 r2 ∧ Squarefree (r1 * s) ∧ Squarefree (r2 * s) ∧
                      Nat.Coprime (r1 * r2 * s) (6 * 577 * N) then
                    ‖a r1 s‖ * ‖a r2 s‖ * ‖Gsum r1 r2 s‖
                  else 0
          (P ^ 2 / ((D : ℝ) ^ ((3 : ℝ) / 2))) *
            Real.sqrt ((S0 : ℝ) * H ^ 2 * SigmaG) ≤
            C * (D : ℝ) ^ ((3 : ℝ) / 2) * (G : ℝ) ^ (-(1 : ℝ) / 2) * (D : ℝ) ^ ε) := by
  intro W ε hε
  obtain ⟨A,ha,hdiv⟩ := subpower 0 ε hε
  obtain ⟨B,hb,hbnd⟩ := corr_bound hp W ε hε
  refine ⟨Real.sqrt (8*A*B),by positivity,?_⟩
  intro N R S G P a hN hR hS hG hg hP hcoeff D H Gsum SigmaG
  have hR' : 0 < R := hR
  have hS' : 0 < S := hS
  have hG' : 0 < G := hG
  have hD : 0 < D := Nat.mul_pos hR hS
  have hH : 0 < H := by dsimp [H]; positivity
  refine final_scale (ε := ε) (R := (R:ℝ)) (σ := SigmaG)
    hP (by positivity) (by positivity) (by positivity) ha hb (by simp [D]) rfl ?_
  apply cutoff_sum hR' hS' hG' _ (by positivity) (by positivity)
  · intro i hi
    obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
    have hrd : R ≤ D := Nat.le_mul_of_pos_right R hS'
    simpa using hdiv D i (by omega) (by omega)
  intro s hs i hi j hj
  obtain ⟨hs,hs'⟩ := mem_Icc.mp hs
  obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
  obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
  split
  next h =>
    obtain ⟨hij,hfi,hfj,hc⟩ := h
    rw [if_pos hij]
    have h1 : i*s ≤ 4*D := (Nat.mul_le_mul hi' hs').trans (by dsimp [D]; exact le_of_eq (by ring))
    have h2 : j*s ≤ 4*D := (Nat.mul_le_mul hj' hs').trans (by dsimp [D]; exact le_of_eq (by ring))
    obtain ⟨hcij,hcs⟩ := Nat.coprime_mul_iff_left.mp hc
    obtain ⟨hci,hcj⟩ := Nat.coprime_mul_iff_left.mp hcij
    have hn : ‖a i s‖ * ‖a j s‖ ≤ 1 := mul_le_one₀ (hcoeff _ _) (norm_nonneg _) (hcoeff _ _)
    refine (mul_le_of_le_one_left (norm_nonneg _) hn).trans ?_
    exact hbnd D (i*s) (j*s) N (Nat.mul_pos (by omega) (by omega)) h1
      (goodmod hfi (hci.mul_left hcs)) (Nat.mul_pos (by omega) (by omega)) h2
      (goodmod hfj (hcj.mul_left hcs)) H hH
  next h => split <;> positivity

theorem SunCollisions : (∀ (Φ : SchwartzMap (ℝ × ℝ) ℂ) (ε : ℝ), 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (N R S0 G : ℕ) (P : ℝ) (a : ℕ → ℕ → ℂ),
          1 ≤ N → 1 ≤ R → 1 ≤ S0 → 1 ≤ G → G ≤ 2 * R → 0 < P →
          (∀ r s : ℕ, ‖a r s‖ ≤ 1) →
          let D : ℕ := R * S0
          let H : ℝ := (D : ℝ) / P
          let Gsum : ℕ → ℕ → ℕ → ℂ := fun r1 r2 s =>
            ∑' h : ℤ × ℤ,
              if h = (0, 0) then 0
              else Φ ((h.1 : ℝ) / H, (h.2 : ℝ) / H) *
                Kd (r1 * s) N h * starRingEnd ℂ (Kd (r2 * s) N h)
          let SigmaG : ℝ :=
            ∑ s ∈ Finset.Icc S0 (2 * S0),
              ∑ r1 ∈ Finset.Icc R (2 * R),
                ∑ r2 ∈ Finset.Icc R (2 * R),
                  if G ≤ Nat.gcd r1 r2 ∧ Squarefree (r1 * s) ∧ Squarefree (r2 * s) ∧
                      Nat.Coprime (r1 * r2 * s) (6 * 577 * N) then
                    ‖a r1 s‖ * ‖a r2 s‖ * ‖Gsum r1 r2 s‖
                  else 0
          (P ^ 2 / ((D : ℝ) ^ ((3 : ℝ) / 2))) *
            Real.sqrt ((S0 : ℝ) * H ^ 2 * SigmaG) ≤
            C * (D : ℝ) ^ ((3 : ℝ) / 2) * (G : ℝ) ^ (-(1 : ℝ) / 2) * (D : ℝ) ^ ε) := by
  exact collisions (SunLow.prime_of_families SunLow.familyGoal)

/- Fourier transforms and Schwartz slices -/
open scoped FourierTransform SchwartzMap Real
open MeasureTheory

lemma phase (x : ℝ) : (↑(Real.fourierChar x) : ℂ) = eC x := by
  rw [Real.fourierChar_apply, eC]
  push_cast
  congr 1
  ring

@[simp] lemma eC_norm (x : ℝ) : ‖eC x‖ = 1 := by rw [← phase, Circle.norm_coe]
lemma eC_add (x y : ℝ) : eC (x+y) = eC x * eC y := by
  rw [eC,eC,eC,Complex.ofReal_add,mul_add,Complex.exp_add]
lemma eC_neg (x : ℝ) : eC (-x) = starRingEnd ℂ (eC x) := by
  simp only [eC, Complex.ofReal_neg, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  congr 1
  ring
lemma eC_cts : Continuous eC := by unfold eC; fun_prop

lemma ft1 (f : ℝ → ℂ) (a : ℝ) :
    𝓕 f a = ∫ x, f x * eC (-(a*x)) := by
  rw [Real.fourier_real_eq]
  apply integral_congr_ae
  filter_upwards with x
  rw [Circle.smul_def, smul_eq_mul, phase, mul_comm x a, mul_comm]

lemma ift1 (f : ℝ → ℂ) (a : ℝ) :
    𝓕⁻ f a = ∫ x, f x * eC (a*x) := by
  rw [Real.fourierInv_eq_fourier_neg, ft1]
  simp

lemma ft2 (W : 𝓢(RPlane,ℂ)) : ∃ V : 𝓢(RPlane,ℂ), (V : RPlane → ℂ) = What W := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e W
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm (𝓕 f),?_⟩
  ext1 u
  change 𝓕 (f : WithLp 2 RPlane → ℂ) (WithLp.toLp 2 u) = _
  rw [Real.fourier_eq, ← (WithLp.volume_preserving_toLp ℝ ℝ).integral_comp
    e.symm.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with v
  rw [Circle.smul_def, smul_eq_mul, phase, WithLp.prod_inner_apply, Real.inner_apply, Real.inner_apply]
  change eC (-(v.1*u.1 + v.2*u.2)) * W v = W v * eC (-(u.1*v.1+u.2*v.2))
  rw [mul_comm v.1 u.1, mul_comm v.2 u.2, mul_comm]

lemma slice_x (W : 𝓢(RPlane,ℂ)) (y : ℝ) : ∃ f : 𝓢(ℝ,ℂ), ∀ x, f x = W (x,y) := by
  let L : ℝ →L[ℝ] RPlane := ContinuousLinearMap.inl ℝ ℝ ℝ
  have hg : Function.HasTemperateGrowth (fun x : ℝ => (x,y)) := by
    have he : (fun x : ℝ => (x,y)) = (L : ℝ → RPlane) + Function.const ℝ (0,y) := by
      funext x; ext <;> simp [L]
    rw [he]
    exact L.hasTemperateGrowth.add (Function.HasTemperateGrowth.const (0,y))
  refine ⟨SchwartzMap.compCLM ℂ hg ?_ W, fun _ => rfl⟩
  exact ⟨1,1,fun x => by simp only [Prod.norm_def,one_mul,pow_one]; linarith [le_max_left ‖x‖ ‖y‖]⟩

lemma slice_y (W : 𝓢(RPlane,ℂ)) (x : ℝ) : ∃ f : 𝓢(ℝ,ℂ), ∀ y, f y = W (x,y) := by
  let L : ℝ →L[ℝ] RPlane := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hg : Function.HasTemperateGrowth (fun y : ℝ => (x,y)) := by
    have he : (fun y : ℝ => (x,y)) = (L : ℝ → RPlane) + Function.const ℝ (x,0) := by
      funext y; ext <;> simp [L]
    rw [he]
    exact L.hasTemperateGrowth.add (Function.HasTemperateGrowth.const (x,0))
  refine ⟨SchwartzMap.compCLM ℂ hg ?_ W, fun _ => rfl⟩
  exact ⟨1,1,fun y => by simp only [Prod.norm_def,one_mul,pow_one]; linarith [le_max_right ‖x‖ ‖y‖]⟩

open scoped FourierTransform SchwartzMap
open MeasureTheory

def semi (W : 𝓢(RPlane,ℂ)) (a y : ℝ) := 𝓕 (fun x : ℝ => W (x,y)) a
lemma semi_eq (W : 𝓢(RPlane,ℂ)) (a y : ℝ) :
    semi W a y = ∫ x : ℝ, W (x,y)*eC (-(a*x)) := ft1 _ _

lemma plane_integrable (W : 𝓢(RPlane,ℂ)) {f : RPlane → ℝ} (hf : Continuous f) :
    Integrable (fun t => W t * eC (f t)) (volume.prod volume) := by
  have he := eC_cts.comp hf
  have hw : Integrable (fun t => ‖W t‖) (volume.prod volume) := W.integrable.norm
  apply hw.mono' (W.continuous.mul he).aestronglyMeasurable
  filter_upwards with t
  simp

lemma semi_ft (W : 𝓢(RPlane,ℂ)) (a b : ℝ) :
    𝓕 (semi W a) b = What W (a,b) := by
  let g : RPlane → ℝ := fun t => -(a*t.1+b*t.2)
  have hi := plane_integrable W (f := g) (by unfold g; fun_prop)
  rw [ft1]
  change _ = ∫ t, W t * eC (g t) ∂(volume.prod volume)
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [semi_eq, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  simp only [g, neg_add, eC_add, mul_assoc]

lemma semi_int (W : 𝓢(RPlane,ℂ)) (a : ℝ) : Integrable (semi W a) := by
  have hi := plane_integrable W (f := fun t => -(a*t.1)) (by fun_prop)
  simp only [funext (semi_eq W a)]
  exact hi.integral_prod_right

def tail2 (x : ℝ) := (1 + ‖x‖)^ (2 : ℕ)
lemma tail_int : Integrable (fun x : ℝ => (tail2 x)⁻¹) := by
  have h : Integrable (fun x : ℝ => (1 + ‖x‖)^(-(2:ℝ))) :=
    integrable_one_add_norm (by simp)
  have h1 (x : ℝ) := Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖) (2:ℝ)
  simpa [tail2,h1] using h

lemma two_weight (W : 𝓢(RPlane,ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ,
      (1+‖y‖)^3 * ‖W (x,y)‖ ≤ C * (tail2 x)⁻¹ ∧
      (1+‖x‖)^3 * ‖W (x,y)‖ ≤ C * (tail2 y)⁻¹ := by
  obtain ⟨C,hc,h⟩ := decay_bound W 5
  refine ⟨C,hc,fun x y => ?_⟩
  have ly : 1 + ‖y‖ ≤ 1 + ‖(x,y)‖ := by rw [Prod.norm_def]; gcongr; exact le_max_right _ _
  have lx : 1 + ‖x‖ ≤ 1 + ‖(x,y)‖ := by rw [Prod.norm_def]; gcongr; exact le_max_left _ _
  have hu := h (x,y)
  rw [show (5:ℕ) = 3+2 by decide,pow_add] at hu
  unfold tail2
  constructor
  · rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_right_comm]
    exact le_trans (by gcongr) hu
  · rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_right_comm]
    exact le_trans (by gcongr) hu

lemma semi_cts (W : 𝓢(RPlane,ℂ)) (a : ℝ) : Continuous (semi W a) := by
  obtain ⟨C,hc,h⟩ := two_weight W
  rw [funext (semi_eq W a)]
  refine continuous_of_dominated (bound := fun x => C * (tail2 x)⁻¹) ?_ ?_
    (tail_int.const_mul _) ?_
  · intro y
    exact ((W.continuous.comp (by fun_prop : Continuous fun x : ℝ => (x,y))).mul
      (eC_cts.comp (by fun_prop : Continuous fun x : ℝ => -(a*x)))).aestronglyMeasurable
  · intro y
    filter_upwards with x
    rw [norm_mul, eC_norm, mul_one]
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by simp))).trans (h x y).1
  · filter_upwards with x
    exact (W.continuous.comp (by fun_prop : Continuous fun y : ℝ => (x,y))).mul continuous_const

lemma semi_ifft (W V : 𝓢(RPlane,ℂ)) (hv : (V : RPlane → ℂ) = What W)
    (a y : ℝ) : 𝓕⁻ (fun b : ℝ => V (a,b)) y = semi W a y := by
  obtain ⟨f,hf⟩ := slice_y V a
  have he : 𝓕 (semi W a) = (fun b => V (a,b)) := by
    funext b
    rw [semi_ft, hv]
  have hi : Integrable (𝓕 (semi W a)) := by rw [he,← funext hf]; exact f.integrable
  rw [← he,(semi_cts W a).fourierInv_fourier_eq (semi_int W a) hi]

/- Absolute convergence for the mixed Fourier transform -/
open scoped FourierTransform SchwartzMap
open MeasureTheory

def Fast (f : RPlane → ℂ) := ∃ C : ℝ, 0 < C ∧ ∀ u, (1 + ‖u‖)^3 * ‖f u‖ ≤ C

lemma semi_fast (W : 𝓢(RPlane,ℂ)) : Fast (fun u => semi W u.1 u.2) := by
  obtain ⟨V,hv⟩ := ft2 W
  obtain ⟨C,hc,h⟩ := two_weight W
  obtain ⟨B,hb,k⟩ := two_weight V
  let I := ∫ x : ℝ, C * (tail2 x)⁻¹
  let J := ∫ x : ℝ, B * (tail2 x)⁻¹
  have hI (a y : ℝ) : (1+‖y‖)^3 * ‖semi W a y‖ ≤ I := by
    rw [semi_eq, ← Real.norm_of_nonneg (by positivity : 0 ≤ (1+‖y‖)^3),
      ← norm_smul, ← integral_smul]
    apply norm_integral_le_of_norm_le (tail_int.const_mul C)
    filter_upwards with x
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, eC_norm,mul_one]
    exact (h x y).1
  have hJ (a y : ℝ) : (1+‖a‖)^3 * ‖semi W a y‖ ≤ J := by
    rw [← semi_ifft W V hv, ift1, ← Real.norm_of_nonneg (by positivity : 0 ≤ (1+‖a‖)^3),
      ← norm_smul, ← integral_smul]
    apply norm_integral_le_of_norm_le (tail_int.const_mul B)
    filter_upwards with x
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, eC_norm,mul_one]
    exact (k a x).2
  refine ⟨|I|+|J|+1, by positivity, ?_⟩
  rintro ⟨a,y⟩
  simp only [Prod.norm_def]
  rcases le_total ‖a‖ ‖y‖ with h|h
  · rw [max_eq_right h]
    linarith [hI a y, le_abs_self I, abs_nonneg J]
  · rw [max_eq_left h]
    linarith [hJ a y, le_abs_self J, abs_nonneg I]

lemma grid_summable (f : IPlane → ℂ) {C : ℝ} (hc : 0 < C)
    (hd : ∀ h, (1+size h)^3 * ‖f h‖ ≤ C) : Summable f := by
  let w := fun h => if h = 0 then (0:ℝ) else ‖f h‖
  have hs : Summable w := by
    refine summable_of_sum_le (fun h => by unfold w; split <;> positivity)
      (radial_mass hc.le (by norm_num : (0:ℝ) < 1) w (by simp [w])
       (fun h => by unfold w; split <;> positivity) ?_)
    intro h
    dsimp only [w]
    split
    · simp [hc.le]
    · simpa using hd h
  have h0 : Summable (fun h : IPlane => if h = 0 then ‖f 0‖ else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun h hh => by simp_all)
  apply Summable.of_norm
  convert h0.add hs using 1
  funext h
  by_cases he : h = 0 <;> simp [he,w]

lemma fast_summable {F : RPlane → ℂ} (hf : Fast F) (t : IPlane → RPlane)
    {M : ℝ} (hm : 0 < M) (ht : ∀ h, 1+size h ≤ M*(1+‖t h‖))
    (f : IPlane → ℂ) (he : ∀ h, ‖f h‖ = ‖F (t h)‖) : Summable f := by
  obtain ⟨C,hc,h⟩ := hf
  apply grid_summable f (show 0 < M^3*C by positivity)
  intro i
  rw [he]
  have hp : 0 ≤ size i := by unfold size; positivity
  calc
    _ ≤ (M*(1+‖t i‖))^3 * ‖F (t i)‖ := by gcongr;exact ht i
    _ ≤ _ := by rw [mul_pow,mul_assoc];gcongr;exact h _

lemma one_shift (a b : ℝ) (h : IPlane) :
    1 + size h ≤ (1+|a|+|b|) * (1+‖(-(a+(h.1:ℝ)),-(b+(h.2:ℝ)))‖) := by
  rw [size,Prod.norm_def, norm_neg, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
  let U := max |a+(h.1:ℝ)| |b+(h.2:ℝ)|
  have hu : 0 ≤ U := by unfold U; positivity
  have hx : |(h.1:ℝ)| ≤ U + |a| := by
    have h1 := abs_sub (a + (h.1:ℝ)) a
    rw [add_sub_cancel_left] at h1
    exact h1.trans (add_le_add_left (le_max_left _ _) _)
  have hy : |(h.2:ℝ)| ≤ U + |b| := by
    have h1 := abs_sub (b + (h.2:ℝ)) b
    rw [add_sub_cancel_left] at h1
    exact h1.trans (add_le_add_left (le_max_right _ _) _)
  have hm : max |(h.1:ℝ)| |(h.2:ℝ)| ≤ U + |a|+|b| :=
    max_le (by linarith [abs_nonneg b]) (by linarith [abs_nonneg a])
  change _ ≤ _ * (1+U)
  nlinarith [abs_nonneg a, abs_nonneg b]

/- Twisted Poisson summation in the product plane -/
open scoped FourierTransform SchwartzMap
open MeasureTheory

lemma shift_one (f : 𝓢(ℝ,ℂ)) (a : ℝ) :
    (∑' n : ℤ, f (n:ℝ) * eC (a*n)) = ∑' n : ℤ, 𝓕 f (-(a+n)) := by
  have he : ∀ n : ℤ, eC (a*n) = fourier n (a : UnitAddCircle) := by
    intro n
    rw [fourier_coe_apply, eC]
    push_cast
    congr 1
    ring
  have h := (SchwartzMap.tsum_eq_tsum_fourier (𝓕⁻ f) a).symm
  rw [FourierTransform.fourier_fourierInv_eq] at h
  simp_rw [he]
  refine h.trans ?_
  apply tsum_congr
  intro n
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe]

def twist (W : 𝓢(RPlane,ℂ)) (a b : ℝ) (h : IPlane) : ℂ :=
  W ((h.1:ℝ), (h.2:ℝ)) * eC (a*h.1+b*h.2)
def dual (W : 𝓢(RPlane,ℂ)) (a b : ℝ) (h : IPlane) : ℂ :=
  What W (-(a+(h.1:ℝ)), -(b+(h.2:ℝ)))

lemma twist_sum (W : 𝓢(RPlane,ℂ)) (a b : ℝ) : Summable (twist W a b) := by
  obtain ⟨C,hc,h⟩ := decay_bound W 3
  apply grid_summable _ hc
  intro z
  simpa [twist,size,Prod.norm_def,Real.norm_eq_abs] using h ((z.1:ℝ),(z.2:ℝ))

lemma dual_sum (W : 𝓢(RPlane,ℂ)) (a b : ℝ) : Summable (dual W a b) := by
  obtain ⟨V,hv⟩ := ft2 W
  apply fast_summable (F := V) (decay_bound V 3)
    (fun h => (-(a+(h.1:ℝ)), -(b+(h.2:ℝ)))) (by positivity : 0 < 1+|a|+|b|)
    (one_shift a b)
  intro h
  simp only [dual,hv]

lemma shift_two (W : 𝓢(RPlane,ℂ)) (a b : ℝ) :
    (∑' h : IPlane, twist W a b h) = ∑' h : IPlane, dual W a b h := by
  let M : ℤ → ℤ → ℂ := fun y x =>
    semi W (-(a+(x:ℝ))) (y:ℝ) * eC (b*y)
  have hs : Summable (Function.uncurry M) := by
    have h : Summable (fun z : IPlane => M z.2 z.1) := by
      refine fast_summable (semi_fast W)
        (fun z => (-(a+(z.1:ℝ)), (z.2:ℝ))) (by positivity : 0 < 1+|a|+|(0:ℝ)|) ?_ _ ?_
      · intro z
        simpa [Prod.norm_def] using one_shift a 0 z
      · intro z
        simp [M]
    exact h.prod_symm
  have hfirst (y : ℤ) : (∑' x : ℤ, twist W a b (x,y)) = ∑' x : ℤ, M y x := by
    obtain ⟨f,hf⟩ := slice_x W y
    have he (x : ℤ) : twist W a b (x,y) = f x * eC (a*x) * eC (b*y) := by
      simp only [twist,hf,eC_add,mul_assoc]
    simp_rw [he]
    rw [tsum_mul_right, shift_one, ← tsum_mul_right]
    apply tsum_congr
    intro x
    simp only [M,semi,SchwartzMap.fourier_coe,funext hf]
  have hlast (x : ℤ) : (∑' y : ℤ, M y x) = ∑' y : ℤ, dual W a b (x,y) := by
    obtain ⟨V,hv⟩ := ft2 W
    obtain ⟨f,hf⟩ := slice_y V (-(a+(x:ℝ)))
    have he (y : ℤ) : M y x = (𝓕⁻ f) (y:ℝ) * eC (b*y) := by
      simp only [M,SchwartzMap.fourierInv_coe,funext hf,semi_ifft W V hv]
    simp_rw [he]
    rw [shift_one, FourierTransform.fourier_fourierInv_eq]
    apply tsum_congr
    intro y
    simp only [hf,dual,hv]
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq (twist W a b)]
  change (∑' p : ℤ × ℤ, twist W a b p.swap) = _
  rw [(twist_sum W a b).prod_symm.tsum_prod, (dual_sum W a b).tsum_prod]
  exact (tsum_congr hfirst).trans (hs.tsum_comm.symm.trans (tsum_congr hlast))

open scoped SchwartzMap
open MeasureTheory

lemma rescale (W : 𝓢(RPlane,ℂ)) {H : ℝ} (hh : 0 < H) :
    ∃ U : 𝓢(RPlane,ℂ), (∀ h : IPlane, U ((h.1:ℝ),(h.2:ℝ)) = W (pt H h)) ∧
      ∀ ξ : RPlane, What U ξ = ((H ^ 2 : ℝ) : ℂ) * What W (H * ξ.1, H * ξ.2) := by
  let E := (LinearEquiv.smulOfNeZero ℝ RPlane H⁻¹ (inv_ne_zero hh.ne')).toContinuousLinearEquiv
  let U := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ E W
  have hu (v : RPlane) : U v = W (H⁻¹ • v) := rfl
  refine ⟨U,?_,?_⟩
  · intro h
    rw [hu]
    simp only [pt, Prod.smul_mk, smul_eq_mul, div_eq_inv_mul]
  intro ξ
  let f := fun v : RPlane => W v * eC (-(H * ξ.1 * v.1 + H * ξ.2 * v.2))
  have hf := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure RPlane)) f hh.le
  simp only [RPlane, Module.finrank_prod, Module.finrank_self, one_add_one_eq_two,
    Complex.real_smul] at hf
  refine Eq.trans ?_ hf
  apply integral_congr_ae
  filter_upwards with v
  simp only [f,hu,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  congr 3
  field_simp

/- The homogeneous congruence and the coprime parametrization -/
abbrev NPair := ℕ × ℕ
abbrev Blocks := NPair × NPair

def boxes (d N : ℕ) : Finset NPair :=
  (range d ×ˢ range d).filter (fun z => F0 z.1 z.2 % d = N % d)
def cells (d e N : ℕ) := boxes d N ×ˢ boxes e N
def fiberOK (d e N : ℕ) (t : IPlane) : Prop :=
  ((d*e:ℕ):ℤ) ∣ (F0Z t.1 t.2 - (N:ℤ)*((e:ℤ)-d)^4)
def offset (d e : ℕ) (z : Blocks) : IPlane :=
  ((e:ℤ)*z.1.1-(d:ℤ)*z.2.1, (e:ℤ)*z.1.2-(d:ℤ)*z.2.2)
def liftGrid (d e : ℕ) (z : Blocks) (w : IPlane) : IPlane :=
  ( (offset d e z).1 + ((d*e:ℕ):ℤ)*w.1,
    (offset d e z).2 + ((d*e:ℕ):ℤ)*w.2 )

def agrees (m : ℕ) (r : ℤ) (t : IPlane) (z : NPair) : Prop :=
  (t.1 : ZMod m) = (r : ZMod m)*z.1 ∧ (t.2 : ZMod m) = (r : ZMod m)*z.2

lemma runits {d e : ℕ} (hc : Nat.Coprime d e) :
    IsUnit (((e:ℤ)-d:ℤ) : ZMod d) ∧ IsUnit (((e:ℤ)-d:ℤ) : ZMod e) := by
  simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_self,sub_zero,zero_sub]
  exact ⟨(ZMod.isUnit_iff_coprime _ _).mpr hc.symm, ((ZMod.isUnit_iff_coprime _ _).mpr hc).neg⟩

lemma hom_test {m : ℕ} {r : ℤ} (N : ℕ) {t : IPlane} {z : NPair}
    (hr : IsUnit (r : ZMod m)) (h : agrees m r t z) :
    (m:ℤ) ∣ F0Z t.1 t.2 - (N:ℤ)*r^4 ↔ F0 z.1 z.2 % m = N % m := by
  change _ ↔ F0 z.1 z.2 ≡ N [MOD m]
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_sub, sub_eq_zero, ← (hr.pow 4).mul_right_inj (b := (F0 z.1 z.2 : ZMod m)) (c := (N : ZMod m))]
  unfold F0Z F0
  push_cast
  rw [h.1,h.2]
  ring_nf

lemma joint_test {d e : ℕ} (hc : Nat.Coprime d e) (N : ℕ) {t : IPlane} {z : Blocks}
    (hl : agrees d ((e:ℤ)-d) t z.1) (hr : agrees e ((e:ℤ)-d) t z.2) :
    fiberOK d e N t ↔
      F0 z.1.1 z.1.2 % d = N % d ∧ F0 z.2.1 z.2.2 % e = N % e := by
  rw [← hom_test N (runits hc).1 hl, ← hom_test N (runits hc).2 hr, fiberOK, Nat.cast_mul]
  exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩,
    fun h => hc.isCoprime.mul_dvd h.1 h.2⟩

lemma lift_matches (d e : ℕ) (z : Blocks) (w : IPlane) :
    agrees d ((e:ℤ)-d) (liftGrid d e z w) z.1 ∧
    agrees e ((e:ℤ)-d) (liftGrid d e z w) z.2 := by
  simp [agrees,liftGrid,offset,ZMod.natCast_self]

lemma box_mem {m N : ℕ} {z : NPair} :
    z ∈ boxes m N ↔ (z.1 < m ∧ z.2 < m) ∧ F0 z.1 z.2 % m = N % m := by
  simp [boxes]

lemma same_match {m N : ℕ} {r : ℤ} {t : IPlane} {x y : NPair}
    (hr : IsUnit (r : ZMod m)) (hx : x ∈ boxes m N) (hy : y ∈ boxes m N)
    (h : agrees m r t x) (h' : agrees m r t y) : x = y := by
  have hh {a b : ℕ} (ha : a < m) (hb : b < m) (h : (r : ZMod m)*a = (r : ZMod m)*b) :
      a = b := by
    simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using
      congrArg ZMod.val (hr.mul_left_cancel h)
  rw [box_mem] at hx hy
  exact Prod.ext (hh hx.1.1 hy.1.1 (h.1.symm.trans h'.1)) (hh hx.1.2 hy.1.2 (h.2.symm.trans h'.2))

lemma find_match {m : ℕ} [NeZero m] {r : ℤ} (hr : IsUnit (r : ZMod m)) (t : IPlane) :
    ∃ z : NPair, (z.1 < m ∧ z.2 < m) ∧ agrees m r t z := by
  obtain ⟨b,hb⟩ := hr.exists_right_inv
  refine ⟨((b*t.1 : ZMod m).val,(b*t.2 : ZMod m).val), ⟨ZMod.val_lt _,ZMod.val_lt _⟩, ?_⟩
  simp only [agrees,ZMod.natCast_zmod_val,← mul_assoc,hb,one_mul,and_self]

lemma lift_ok {d e N : ℕ} (hc : Nat.Coprime d e) {z : Blocks}
    (hz : z ∈ cells d e N) (w : IPlane) : fiberOK d e N (liftGrid d e z w) := by
  have h := lift_matches d e z w
  apply (joint_test (z := z) hc N h.1 h.2).mpr
  rw [cells,mem_product,box_mem,box_mem] at hz
  exact ⟨hz.1.2,hz.2.2⟩

def joinCell {d e N : ℕ} (hc : Nat.Coprime d e) :
    ↥(cells d e N) × IPlane → {t // fiberOK d e N t} :=
  fun z => ⟨liftGrid d e z.1.val z.2, lift_ok hc z.1.property z.2⟩

lemma inj_cell {d e N : ℕ} (hd : 0 < d) (he : 0 < e) (hc : Nat.Coprime d e) :
    Function.Injective (joinCell (N := N) hc) := by
  rintro ⟨⟨x,hx⟩,v⟩ ⟨⟨y,hy⟩,w⟩ h
  have eq : liftGrid d e x v = liftGrid d e y w := congrArg Subtype.val h
  have h1 := lift_matches d e x v
  have h2 := lift_matches d e y w
  rw [eq] at h1
  have hxy : x = y := by
    rw [cells,mem_product] at hx hy
    exact Prod.ext (same_match (runits hc).1 hx.1 hy.1 h1.1 h2.1)
      (same_match (runits hc).2 hx.2 hy.2 h1.2 h2.2)
  subst y
  have hne : ((d*e:ℕ):ℤ) ≠ 0 := by positivity
  have hvw : v = w := by
    simp only [liftGrid,Prod.mk.injEq,add_right_inj,mul_right_inj' hne] at eq
    exact Prod.ext eq.1 eq.2
  subst w
  rfl

lemma onto_cell {d e N : ℕ} (hd : 0 < d) (he : 0 < e) (hc : Nat.Coprime d e) :
    Function.Surjective (joinCell (N := N) hc) := by
  rintro ⟨t,ht⟩
  letI : NeZero d := ⟨hd.ne'⟩
  letI : NeZero e := ⟨he.ne'⟩
  obtain ⟨x,hx,h1⟩ := find_match (runits hc).1 t
  obtain ⟨y,hy,h2⟩ := find_match (runits hc).2 t
  have hz := (joint_test (z := (x,y)) hc N h1 h2).mp ht
  have hm : (x,y) ∈ cells d e N := by
    rw [cells,mem_product,box_mem,box_mem]
    exact ⟨⟨hx,hz.1⟩,⟨hy,hz.2⟩⟩
  have hrep (l : ℤ) (u v : ℕ)
      (hl : (l:ZMod d) = (((e:ℤ)-d:ℤ) : ZMod d)*u)
      (hr : (l:ZMod e) = (((e:ℤ)-d:ℤ) : ZMod e)*v) :
      ((d*e:ℕ):ℤ) ∣ l - ((e:ℤ)*u - (d:ℤ)*v) := by
    rw [Nat.cast_mul]
    apply hc.isCoprime.mul_dvd
    · rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,hl]
      simp [ZMod.natCast_self]
    · rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,hr]
      simp [ZMod.natCast_self]
  obtain ⟨s,hs⟩ := hrep _ _ _ h1.1 h2.1
  obtain ⟨r,hr⟩ := hrep _ _ _ h1.2 h2.2
  refine ⟨(⟨(x,y),hm⟩,(s,r)),Subtype.ext ?_⟩
  change liftGrid d e (x,y) (s,r) = t
  apply Prod.ext <;> simp only [liftGrid,offset] <;> omega

open scoped Classical in
lemma push_sum {d e N : ℕ} (hd : 0 < d) (he : 0 < e) (hc : Nat.Coprime d e)
    (f : Blocks → IPlane → ℂ) (F : IPlane → ℂ)
    (hs : ∀ z, Summable (f z))
    (hf : ∀ z w, f z w = F (liftGrid d e z w)) :
    (∑ z ∈ cells d e N, ∑' w : IPlane, f z w) =
    ∑' t : IPlane, if fiberOK d e N t then F t else 0 := by
  let E : ↥(cells d e N) × IPlane ≃ {t // fiberOK d e N t} :=
    Equiv.ofBijective (joinCell hc) ⟨inj_cell hd he hc, onto_cell hd he hc⟩
  let u : ↥(cells d e N) × IPlane → ℂ := fun h => f h.1.val h.2
  have su : Summable u := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun i => norm_nonneg (u i))).mpr
    exact ⟨fun z => (hs z.val).norm, (hasSum_fintype _).summable⟩
  let V := fun t => if fiberOK d e N t then F t else 0
  have hv : Function.support V ⊆ {t | fiberOK d e N t} := by
    intro t h
    change V t ≠ 0 at h
    by_contra hn
    exact h (if_neg hn)
  calc
    _ = ∑' h, u h := by
      rw [su.tsum_prod,tsum_fintype]
      exact (Finset.sum_coe_sort (cells d e N) (fun z => ∑' w, f z w)).symm
    _ = ∑' h, V (E h).val := by
      apply tsum_congr
      intro h
      simp only [V, if_pos (E h).property]
      exact hf h.1.val h.2
    _ = ∑' t : {t // fiberOK d e N t}, V t.val := E.tsum_eq (fun t => V t.val)
    _ = _ := tsum_subtype_eq_of_support_subset hv

/- Reassembling phases and pushing the dual sum onto the lattice -/
open scoped SchwartzMap

def arg (q : ℕ) (h : IPlane) (x : NPair) : ℝ :=
  (((h.1*(x.1:ℤ)+h.2*(x.2:ℤ)):ℤ) : ℝ)/(q:ℝ)
def freq (d e : ℕ) (z : Blocks) : RPlane :=
  (((offset d e z).1 : ℝ) / ((d*e:ℕ):ℝ), ((offset d e z).2 : ℝ) / ((d*e:ℕ):ℝ))

lemma kd_exp (q N : ℕ) (h : IPlane) :
    Kd q N h = (Real.sqrt (q:ℝ) : ℂ)⁻¹ * ∑ x ∈ boxes q N, eC (arg q h x) := by
  rw [boxes,Finset.sum_filter]
  rfl

lemma kd_prod (W : 𝓢(RPlane,ℂ)) {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (N : ℕ) (h : IPlane) :
    W ((h.1:ℝ),(h.2:ℝ))*Kd d N h * starRingEnd ℂ (Kd e N h) =
    (Real.sqrt ((d*e:ℕ):ℝ):ℂ)⁻¹ * ∑ z ∈ cells d e N, twist W (freq d e z).1 (freq d e z).2 h := by
  have heq : ∀ (x y : NPair),
      eC (arg d h x) * starRingEnd ℂ (eC (arg e h y)) =
      eC ((freq d e (x,y)).1*h.1 + (freq d e (x,y)).2*h.2) := by
    intro x y
    rw [← eC_neg,← eC_add]
    congr 1
    unfold arg freq offset
    push_cast
    field_simp
    <;> ring
  have hexp : (∑ x ∈ boxes d N, eC (arg d h x)) *
      (∑ y ∈ boxes e N, starRingEnd ℂ (eC (arg e h y))) =
      ∑ z ∈ cells d e N, eC ((freq d e z).1*h.1+(freq d e z).2*h.2) := by
    rw [Finset.sum_mul_sum,cells,Finset.sum_product]
    simp_rw [heq]
  rw [kd_exp,kd_exp, map_mul,map_inv₀, Complex.conj_ofReal,map_sum,
    Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv]
  simp only [twist,← Finset.mul_sum,← hexp]
  ring

open scoped SchwartzMap
lemma poisson : (∀ (W : SchwartzMap (ℝ × ℝ) ℂ) (d e N : ℕ) (H : ℝ),
      1 ≤ d → 1 ≤ e → Nat.Coprime d e → 0 < H →
      (∑' h : ℤ × ℤ,
        W ((h.1 : ℝ) / H, (h.2 : ℝ) / H) * Kd d N h * starRingEnd ℂ (Kd e N h)) =
      (((H ^ 2 / Real.sqrt ((d * e : ℕ) : ℝ)) : ℝ) : ℂ) *
        ∑' t : ℤ × ℤ,
          if ((d * e : ℕ) : ℤ) ∣ (F0Z t.1 t.2 - (N : ℤ) * ((e : ℤ) - (d : ℤ)) ^ 4) then
            What W (-(H * (t.1 : ℝ) / ((d * e : ℕ) : ℝ)), -(H * (t.2 : ℝ) / ((d * e : ℕ) : ℝ)))
          else 0) := by
  classical
  intro W d e N H hd he hc hh
  obtain ⟨U,hu,hs⟩ := rescale W hh
  let q := ((d*e:ℕ):ℝ)
  let a := fun z => (freq d e z).1
  let b := fun z => (freq d e z).2
  let T := fun z => twist U (a z) (b z)
  let V := fun z => dual U (a z) (b z)
  let D := fun t : IPlane => What W (-(H*(t.1:ℝ)/q),-(H*(t.2:ℝ)/q))
  have hq : q ≠ 0 := by unfold q; positivity
  have hv (z : Blocks) (w : IPlane) :
      V z w = ((H^2:ℝ):ℂ)*D (liftGrid d e z w) := by
    dsimp only [V,dual]
    rw [hs]
    unfold D
    congr 2
    ext <;> simp only [a,b,freq,liftGrid,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    all_goals change H * -(_ / q + _) = -(H * (_ + q * _) / q)
    all_goals field_simp <;> ring
  have hpush := push_sum (N := N) hd he hc V (fun t => ((H^2:ℝ):ℂ)*D t)
    (fun z => dual_sum U (a z) (b z)) hv
  have hswap : (∑' h, ∑ z ∈ cells d e N, T z h) =
      ∑ z ∈ cells d e N, ∑' h, V z h := by
    rw [Summable.tsum_finsetSum (f := T) (fun z _ => twist_sum U (a z) (b z))]
    exact sum_congr rfl (fun z _ => shift_two U (a z) (b z))
  have hw (h : IPlane) : W ((h.1:ℝ)/H,(h.2:ℝ)/H) = U ((h.1:ℝ),(h.2:ℝ)) := (hu h).symm
  simp_rw [hw,kd_prod U hd he N]
  change (∑' h, (Real.sqrt q:ℂ)⁻¹ * ∑ z ∈ cells d e N, T z h) = _
  rw [tsum_mul_left,hswap,hpush]
  have hdis (t : IPlane) : (if fiberOK d e N t then ((H^2:ℝ):ℂ) * D t else 0) =
      ((H^2:ℝ):ℂ) * (if fiberOK d e N t then D t else 0) := by split <;> simp
  simp_rw [hdis]
  rw [tsum_mul_left,← mul_assoc,Complex.ofReal_div,div_eq_mul_inv,mul_comm (Real.sqrt q:ℂ)⁻¹]
  congr 1
  apply tsum_congr
  intro t
  by_cases ht : fiberOK d e N t <;> simp only [fiberOK] at ht <;> simp [fiberOK,ht,D,q]

end SunWindow
end

theorem Conjectures.SunTwentyFour.CriticalDivisorTrichotomyAndCoprimeCrt : (by
  classical
  let F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
  let F0Z : ℤ → ℤ → ℤ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
  let eC : ℝ → ℂ := fun θ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
  let Kd : ℕ → ℕ → ℤ × ℤ → ℂ := fun d N h =>
    ((Real.sqrt (d : ℝ) : ℂ)⁻¹) *
      ∑ z ∈ Finset.range d ×ˢ Finset.range d,
        if F0 z.1 z.2 % d = N % d then
          eC ((((h.1 * (z.1 : ℤ) + h.2 * (z.2 : ℤ)) : ℤ) : ℝ) / (d : ℝ))
        else 0
  let What : SchwartzMap (ℝ × ℝ) ℂ → ℝ × ℝ → ℂ := fun W ξ =>
    MeasureTheory.integral MeasureTheory.volume
      (fun v : ℝ × ℝ => W v * eC (-(ξ.1 * v.1 + ξ.2 * v.2)))
  exact
    (∀ (X κ : ℝ) (d : ℕ),
      1 < X → 1 ≤ d → Squarefree d →
      let α : ℝ := Real.log (d : ℝ) / Real.log X
      let t : ℝ := 3 * α - 1
      let u : ℝ := 2 * α - (1 : ℝ) / 2
      let y : ℝ := (1 : ℝ) / 2 - α
      (1 : ℝ) / 3 < α → α < (1 : ℝ) / 2 → 0 < κ → κ < y →
      (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ X ^ u) →
      (∀ p q : ℕ, p.Prime → q.Prime → p ∣ d → q ∣ d → p ≠ q →
        (p : ℝ) * (q : ℝ) ^ 2 ≤ X ^ (3 - 6 * α - 3 * κ)) →
      ((¬ ∃ e : ℕ, e ∣ d ∧ t + κ ≤ Real.log (e : ℝ) / Real.log X ∧
          Real.log (e : ℝ) / Real.log X ≤ u) ↔
       (¬ ∃ e : ℕ, e ∣ d ∧ y ≤ Real.log (e : ℝ) / Real.log X ∧
          Real.log (e : ℝ) / Real.log X ≤ 2 * y - κ)) ∧
      ((¬ ∃ e : ℕ, e ∣ d ∧ t + κ ≤ Real.log (e : ℝ) / Real.log X ∧
          Real.log (e : ℝ) / Real.log X ≤ u) →
        (d.primeFactors.filter (fun p => X ^ (2 * y - κ) < (p : ℝ))).card ≤ 1 ∧
        ∃ (V p S : ℕ), p.Prime ∧ d = V * p * S ∧
          y - κ < Real.log (V : ℝ) / Real.log X ∧ Real.log (V : ℝ) / Real.log X < y ∧
          y - κ < Real.log (p : ℝ) / Real.log X ∧ Real.log (p : ℝ) / Real.log X < y ∧
          t < Real.log (S : ℝ) / Real.log X ∧ Real.log (S : ℝ) / Real.log X < t + κ)) ∧
    (∃ (X : ℝ) (d : ℕ) (κ : ℝ),
      1 < X ∧ 1 ≤ d ∧ Squarefree d ∧
      let α : ℝ := Real.log (d : ℝ) / Real.log X
      (3 : ℝ) / 8 < α ∧ α < (1 : ℝ) / 2 ∧
      0 < κ ∧ κ < (1 : ℝ) / 2 - α ∧
      (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ X ^ (2 * α - (1 : ℝ) / 2)) ∧
      (∀ p q : ℕ, p.Prime → q.Prime → p ∣ d → q ∣ d → p ≠ q →
        (p : ℝ) * (q : ℝ) ^ 2 ≤ X ^ (3 - 6 * α - 3 * κ)) ∧
      ¬ ∃ e : ℕ, e ∣ d ∧
        3 * α - 1 + κ ≤ Real.log (e : ℝ) / Real.log X ∧
        Real.log (e : ℝ) / Real.log X ≤ 2 * α - (1 : ℝ) / 2) ∧
    (let e1 : ℝ := (205 : ℝ) / 1000
     let e2 : ℝ := (98 : ℝ) / 1000
     let e3 : ℝ := (97 : ℝ) / 1000
     let vec : Fin 3 → ℝ := fun i => match i with | 0 => e1 | 1 => e2 | 2 => e3
     e1 + e2 + e3 = (2 : ℝ) / 5 ∧ (3 : ℝ) / 8 < e1 + e2 + e3 ∧
     ∀ S : Finset (Fin 3), ¬ ((21 : ℝ) / 100 ≤ ∑ i ∈ S, vec i ∧ ∑ i ∈ S, vec i ≤ (3 : ℝ) / 10)) ∧
    (∀ (Φ : SchwartzMap (ℝ × ℝ) ℂ) (ε : ℝ), 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (N R S0 G : ℕ) (P : ℝ) (a : ℕ → ℕ → ℂ),
          1 ≤ N → 1 ≤ R → 1 ≤ S0 → 1 ≤ G → G ≤ 2 * R → 0 < P →
          (∀ r s : ℕ, ‖a r s‖ ≤ 1) →
          let D : ℕ := R * S0
          let H : ℝ := (D : ℝ) / P
          let Gsum : ℕ → ℕ → ℕ → ℂ := fun r1 r2 s =>
            ∑' h : ℤ × ℤ,
              if h = (0, 0) then 0
              else Φ ((h.1 : ℝ) / H, (h.2 : ℝ) / H) *
                Kd (r1 * s) N h * starRingEnd ℂ (Kd (r2 * s) N h)
          let SigmaG : ℝ :=
            ∑ s ∈ Finset.Icc S0 (2 * S0),
              ∑ r1 ∈ Finset.Icc R (2 * R),
                ∑ r2 ∈ Finset.Icc R (2 * R),
                  if G ≤ Nat.gcd r1 r2 ∧ Squarefree (r1 * s) ∧ Squarefree (r2 * s) ∧
                      Nat.Coprime (r1 * r2 * s) (6 * 577 * N) then
                    ‖a r1 s‖ * ‖a r2 s‖ * ‖Gsum r1 r2 s‖
                  else 0
          (P ^ 2 / ((D : ℝ) ^ ((3 : ℝ) / 2))) *
            Real.sqrt ((S0 : ℝ) * H ^ 2 * SigmaG) ≤
            C * (D : ℝ) ^ ((3 : ℝ) / 2) * (G : ℝ) ^ (-(1 : ℝ) / 2) * (D : ℝ) ^ ε) ∧
    (∀ (W : SchwartzMap (ℝ × ℝ) ℂ) (d e N : ℕ) (H : ℝ),
      1 ≤ d → 1 ≤ e → Nat.Coprime d e → 0 < H →
      (∑' h : ℤ × ℤ,
        W ((h.1 : ℝ) / H, (h.2 : ℝ) / H) * Kd d N h * starRingEnd ℂ (Kd e N h)) =
      (((H ^ 2 / Real.sqrt ((d * e : ℕ) : ℝ)) : ℝ) : ℂ) *
        ∑' t : ℤ × ℤ,
          if ((d * e : ℕ) : ℤ) ∣ (F0Z t.1 t.2 - (N : ℤ) * ((e : ℤ) - (d : ℤ)) ^ 4) then
            What W (-(H * (t.1 : ℝ) / ((d * e : ℕ) : ℝ)), -(H * (t.2 : ℝ) / ((d * e : ℕ) : ℝ)))
          else 0) ∧
    (∀ (p N : ℕ) (hp : p.Prime), Nat.Coprime p (6 * 577 * N) →
      letI : Fact p.Prime := ⟨hp⟩
      ∀ u v : ZMod p × ZMod p,
        let Cp : Finset (ZMod p × ZMod p) :=
          Finset.univ.filter (fun z => z.1 ^ 4 + (z.2 * (z.1 + 6 * z.2)) ^ 2 = (N : ZMod p))
        let ep : ZMod p → ℂ := fun x =>
          Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) / (p : ℂ)))
        let Psi : ZMod p × ZMod p → ℂ := fun w =>
          ∑ z ∈ Cp, ep (w.1 * z.1 + w.2 * z.2)
        (∑ lam ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0),
          Psi (lam * u.1, lam * u.2) * starRingEnd ℂ (Psi (lam * v.1, lam * v.2))) =
        (p : ℂ) * (((Cp ×ˢ Cp).filter
          (fun zz => u.1 * zz.1.1 + u.2 * zz.1.2 = v.1 * zz.2.1 + v.2 * zz.2.2)).card : ℂ) -
          (Cp.card : ℂ) ^ 2)) := by
  exact ⟨SunWindow.triReal, SunWindow.witness, SunWindow.model, SunWindow.SunCollisions,
    SunWindow.poisson, SunWindow.incidence⟩
