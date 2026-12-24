import Mathlib
import Conjectures.CenterManuscripts.FieldBoundedRootTable
import Conjectures.CenterManuscripts.UnitMembershipProgram
import Conjectures.CenterManuscripts.LaurentOrbitSearch.HeightBound

/-!
# Pre-period / period congruence engine and Case 3 `Partrec` solver for
`L-center-manuscripts-laurent-orbit-search`.
-/

namespace LaurentOrbit

open FieldSysCommon Computable RepTest
open scoped Classical

/-! ## Generic `Partrec` list combinators (`partMapL` and `partFilterL`) -/

section PartList

variable {U V W : Type} [Primcodable U] [Primcodable V] [Primcodable W] [Inhabited V]

def partMapStep (f : U × V →. W) (xs : U → List V) (u : U) (n : ℕ) : Part (List W) :=
  Nat.rec (motive := fun _ => Part (List W)) (Part.some [])
    (fun i r => r.bind fun acc => (f (u, (xs u).getD i default)).map fun w => acc ++ [w]) n

def partMapL (xs : U → List V) (f : U × V →. W) (u : U) : Part (List W) :=
  partMapStep f xs u (xs u).length

lemma partMapP {xs : U → List V} {f : U × V →. W} (cx : Computable xs) (cf : Partrec f) :
    Partrec (partMapL xs f) := by
  have hget : Computable (fun z : U × (ℕ × List W) => (xs z.1).getD z.2.1 default) :=
    (Primrec.list_getD default).to_comp.comp (cx.comp fst) (fst.comp snd)
  have hstep : Partrec₂ (fun u : U => fun v : ℕ × List W =>
      (f (u, (xs u).getD v.1 default)).map fun w => v.2 ++ [w]) :=
    ((cf.comp (fst.pair hget)).map
      (Primrec.list_append.to_comp.comp (snd.comp (snd.comp fst))
        (list_cons.comp snd (const []))).to₂).to₂
  exact Partrec.nat_rec (list_length.comp cx) (Partrec.const' (Part.some [])) hstep

omit [Primcodable U] [Primcodable V] [Primcodable W] in
lemma partMapStep_ok (xs : U → List V) (f : U × V →. W) (u : U) (R : V → W → Prop)
    (n : ℕ) (hn : n ≤ (xs u).length)
    (h : ∀ v ∈ xs u, ∃ w ∈ f (u, v), R v w) :
    ∃ ws ∈ partMapStep f xs u n, List.Forall₂ R ((xs u).take n) ws := by
  induction n with
  | zero => exact ⟨[], Part.mem_some _, by simp⟩
  | succ n ih =>
    obtain ⟨ws, hws, hrel⟩ := ih (by omega)
    have hlt : n < (xs u).length := by omega
    have hmem : (xs u).getD n default ∈ xs u := by
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem hlt
    obtain ⟨w, hw, hRw⟩ := h _ hmem
    refine ⟨ws ++ [w], Part.mem_bind_iff.mpr ⟨ws, hws, (Part.mem_map_iff _).mpr ⟨w, hw, rfl⟩⟩, ?_⟩
    rw [List.take_succ, List.getElem?_eq_getElem hlt, Option.toList_some]
    have hfa : ∀ {l₁ l₂ : List V} {r₁ r₂ : List W},
        List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
      intro l₁ l₂ r₁ r₂ h1 h2
      induction h1 with
      | nil => exact h2
      | cons ha _ ih => exact List.Forall₂.cons ha ih
    refine hfa hrel (List.Forall₂.cons ?_ List.Forall₂.nil)
    rwa [List.getD_eq_getElem _ _ hlt] at hRw

omit [Primcodable U] [Primcodable V] [Primcodable W] in
lemma partMapL_ok (xs : U → List V) (f : U × V →. W) (u : U) (R : V → W → Prop)
    (h : ∀ v ∈ xs u, ∃ w ∈ f (u, v), R v w) :
    ∃ ws ∈ partMapL xs f u, List.Forall₂ R (xs u) ws := by
  obtain ⟨ws, hws, hrel⟩ := partMapStep_ok xs f u R (xs u).length le_rfl h
  exact ⟨ws, hws, by rwa [List.take_length] at hrel⟩

def partFilterStep (f : U × V →. Bool) (xs : U → List V) (u : U) (n : ℕ) : Part (List V) :=
  Nat.rec (motive := fun _ => Part (List V)) (Part.some [])
    (fun i r => r.bind fun acc =>
      let v := (xs u).getD i default
      (f (u, v)).map fun b => if b then acc ++ [v] else acc) n

def partFilterL (xs : U → List V) (f : U × V →. Bool) (u : U) : Part (List V) :=
  partFilterStep f xs u (xs u).length

lemma partFilterP {xs : U → List V} {f : U × V →. Bool} (cx : Computable xs) (cf : Partrec f) :
    Partrec (partFilterL xs f) := by
  have hget : Computable (fun z : U × (ℕ × List V) => (xs z.1).getD z.2.1 default) :=
    (Primrec.list_getD default).to_comp.comp (cx.comp fst) (fst.comp snd)
  have happ : Computable (fun z : (U × (ℕ × List V)) × Bool =>
      if z.2 then z.1.2.2 ++ [(xs z.1.1).getD z.1.2.1 default] else z.1.2.2) := by
    have h1 : Computable (fun z : (U × (ℕ × List V)) × Bool =>
        z.1.2.2 ++ [(xs z.1.1).getD z.1.2.1 default]) :=
      Primrec.list_append.to_comp.comp (snd.comp (snd.comp fst))
        (list_cons.comp (hget.comp fst) (const ([] : List V)))
    apply (Computable.cond snd h1 (snd.comp (snd.comp fst))).of_eq
    rintro ⟨z, b⟩; cases b <;> rfl
  have hstep : Partrec₂ (fun u : U => fun v : ℕ × List V =>
      (f (u, (xs u).getD v.1 default)).map fun b =>
        if b then v.2 ++ [(xs u).getD v.1 default] else v.2) :=
    ((cf.comp (fst.pair hget)).map happ.to₂).to₂
  exact Partrec.nat_rec (list_length.comp cx) (Partrec.const' (Part.some [])) hstep

omit [Primcodable U] [Primcodable V] in
lemma partFilterStep_ok (xs : U → List V) (f : U × V →. Bool) (u : U) (P : V → Prop)
    (n : ℕ) (hn : n ≤ (xs u).length)
    (h : ∀ v ∈ xs u, reflectsP (f (u, v)) (P v)) :
    ∃ ws ∈ partFilterStep f xs u n, ∀ v, v ∈ ws ↔ v ∈ (xs u).take n ∧ P v := by
  induction n with
  | zero => exact ⟨[], Part.mem_some _, by simp⟩
  | succ n ih =>
    obtain ⟨ws, hws, hiff⟩ := ih (by omega)
    have hlt : n < (xs u).length := by omega
    set v0 := (xs u).getD n default
    have hv0_eq : v0 = (xs u)[n] := List.getD_eq_getElem _ _ hlt
    have hv0_mem : v0 ∈ xs u := hv0_eq ▸ List.getElem_mem hlt
    obtain ⟨b, hb, hbiff⟩ := h v0 hv0_mem
    refine ⟨if b then ws ++ [v0] else ws,
      Part.mem_bind_iff.mpr ⟨ws, hws, (Part.mem_map_iff _).mpr ⟨b, hb, rfl⟩⟩, ?_⟩
    intro v
    rw [List.take_succ, List.getElem?_eq_getElem hlt, Option.toList_some, List.mem_append,
      List.mem_singleton, ← hv0_eq]
    cases b with
    | true =>
      have hPv0 : P v0 := hbiff.mp rfl
      simp only [↓reduceIte, List.mem_append, List.mem_singleton, hiff]
      constructor
      · rintro (⟨ht, hP⟩ | rfl)
        · exact ⟨Or.inl ht, hP⟩
        · exact ⟨Or.inr rfl, hPv0⟩
      · rintro ⟨ht | rfl, hP⟩
        · exact Or.inl ⟨ht, hP⟩
        · exact Or.inr rfl
    | false =>
      have hnotPv0 : ¬ P v0 := fun hp => Bool.false_ne_true (hbiff.mpr hp)
      simp only [Bool.false_eq_true, ↓reduceIte, hiff]
      constructor
      · rintro ⟨ht, hP⟩; exact ⟨Or.inl ht, hP⟩
      · rintro ⟨ht | rfl, hP⟩
        · exact ⟨ht, hP⟩
        · exact absurd hP hnotPv0

omit [Primcodable U] [Primcodable V] in
lemma partFilterL_ok (xs : U → List V) (f : U × V →. Bool) (u : U) (P : V → Prop)
    (h : ∀ v ∈ xs u, reflectsP (f (u, v)) (P v)) :
    ∃ ws ∈ partFilterL xs f u, ∀ v, v ∈ ws ↔ v ∈ xs u ∧ P v := by
  obtain ⟨ws, hws, hiff⟩ := partFilterStep_ok xs f u P (xs u).length le_rfl h
  refine ⟨ws, hws, fun v => ?_⟩
  simpa [List.take_length] using hiff v

end PartList

/-! ## Algebraic congruence lemmas modulo `D · Osub a s` -/

section CongruenceAlgebra

variable {K : Type} [Field K] [NumberField K]

/-- Every `g ∈ Osub a s` is eventually periodic modulo `D · Osub a s`; if `g⁻¹ ∈ Osub a s`,
it has pure period (`a = 0`). -/
lemma exists_preperiod_period {a : K} {s : B} {D : ℕ} (hD : 0 < D) {g : K}
    (hg : g ∈ Osub a s) :
    ∃ (ap e : ℕ), 1 ≤ e ∧ (g ^ (ap + e) - g ^ ap) * ((D : K)⁻¹) ∈ Osub a s := by
  let A_O : Submodule ℤ K := (Osub a s).toSubmodule
  have hfin : Finite (A_O ⧸ (nsmulAddMonoidHom (α := A_O) D).range) :=
    QuotientCover.finite_mod A_O D hD
  let q : ℕ → A_O ⧸ (nsmulAddMonoidHom (α := A_O) D).range :=
    fun n => QuotientAddGroup.mk ⟨g ^ n, (Osub a s).pow_mem hg n⟩
  obtain ⟨m, n, hne, hEq⟩ := Finite.exists_ne_map_eq_of_infinite q
  have hdiff : ∀ {i j : ℕ}, i < j → q i = q j →
      (g ^ (i + (j - i)) - g ^ i) * ((D : K)⁻¹) ∈ Osub a s := by
    intro i j hlt heq
    have hmem : (⟨g ^ j, (Osub a s).pow_mem hg j⟩ : A_O) - ⟨g ^ i, (Osub a s).pow_mem hg i⟩ ∈
        (nsmulAddMonoidHom (α := A_O) D).range := by
      rw [← QuotientAddGroup.eq_iff_sub_mem]
      exact heq.symm
    obtain ⟨⟨w, hw⟩, hDw⟩ := hmem
    have hDwK : (D : K) * w = g ^ j - g ^ i := by
      have := congrArg Subtype.val hDw
      simpa [nsmulAddMonoidHom, nsmul_eq_mul] using this
    have hD0 : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have heq' : (g ^ (i + (j - i)) - g ^ i) * (D : K)⁻¹ = w := by
      rw [Nat.add_sub_of_le hlt.le, ← hDwK, mul_comm (D : K) w, mul_assoc,
        mul_inv_cancel₀ hD0, mul_one]
    rwa [heq']
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨m, n - m, by omega, hdiff hlt hEq⟩
  · exact ⟨n, m - n, by omega, hdiff hgt hEq.symm⟩

lemma exists_pure_period {a : K} {s : B} {D : ℕ} (hD : 0 < D) {g : K}
    (hg : g ∈ Osub a s) (hgi : g⁻¹ ∈ Osub a s) (hg0 : g ≠ 0) :
    ∃ e : ℕ, 1 ≤ e ∧ (g ^ e - 1) * ((D : K)⁻¹) ∈ Osub a s := by
  obtain ⟨ap, e, he, hmem⟩ := exists_preperiod_period hD hg
  refine ⟨e, he, ?_⟩
  have hmul := (Osub a s).mul_mem ((Osub a s).pow_mem hgi ap) hmem
  have heq : (g⁻¹) ^ ap * ((g ^ (ap + e) - g ^ ap) * (D : K)⁻¹) = (g ^ e - 1) * (D : K)⁻¹ := by
    rw [pow_add, inv_pow]
    have hgp : g ^ ap ≠ 0 := pow_ne_zero ap hg0
    field_simp [hgp]
  rwa [heq] at hmul

lemma pow_sub_div_mem {a : K} {s : B} {D : ℕ} (hD : 0 < D) {u v : K}
    (hu : u ∈ Osub a s) (hv : v ∈ Osub a s) (huv : (u - v) * (D : K)⁻¹ ∈ Osub a s) :
    ∀ k : ℕ, (u ^ k - v ^ k) * (D : K)⁻¹ ∈ Osub a s := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := (Osub a s).mul_mem hu ih
    have h2 := (Osub a s).mul_mem huv ((Osub a s).pow_mem hv k)
    have hsum := (Osub a s).add_mem h1 h2
    have heq : u * ((u ^ k - v ^ k) * (D : K)⁻¹) + (u - v) * (D : K)⁻¹ * v ^ k =
        (u ^ (k + 1) - v ^ (k + 1)) * (D : K)⁻¹ := by
      rw [pow_succ, pow_succ]; ring
    rwa [heq] at hsum

lemma zpow_sub_div_mem {a : K} {s : B} {D : ℕ} (hD : 0 < D) {u v : K}
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu : u ∈ Osub a s) (hv : v ∈ Osub a s)
    (hui : u⁻¹ ∈ Osub a s) (hvi : v⁻¹ ∈ Osub a s)
    (huv : (u - v) * (D : K)⁻¹ ∈ Osub a s) :
    ∀ k : ℤ, (u ^ k - v ^ k) * (D : K)⁻¹ ∈ Osub a s := by
  intro k
  cases k with
  | ofNat n =>
    simpa [zpow_natCast] using pow_sub_div_mem hD hu hv huv n
  | negSucc n =>
    have hinv_diff : (u⁻¹ - v⁻¹) * (D : K)⁻¹ ∈ Osub a s := by
      have hm := (Osub a s).mul_mem ((Osub a s).neg_mem ((Osub a s).mul_mem hui hvi)) huv
      have heq : -(u⁻¹ * v⁻¹) * ((u - v) * (D : K)⁻¹) = (u⁻¹ - v⁻¹) * (D : K)⁻¹ := by
        field_simp [hu0, hv0]; ring
      rwa [heq] at hm
    simpa [zpow_negSucc, ← inv_pow] using pow_sub_div_mem hD hui hvi hinv_diff (n + 1)

lemma cong_mul_div_mem {a : K} {s : B} {D : ℕ} {u₁ v₁ u₂ v₂ : K}
    (hu₁ : u₁ ∈ Osub a s) (hv₂ : v₂ ∈ Osub a s)
    (h1 : (u₁ - v₁) * (D : K)⁻¹ ∈ Osub a s) (h2 : (u₂ - v₂) * (D : K)⁻¹ ∈ Osub a s) :
    (u₁ * u₂ - v₁ * v₂) * (D : K)⁻¹ ∈ Osub a s := by
  have hm := (Osub a s).add_mem ((Osub a s).mul_mem hu₁ h2) ((Osub a s).mul_mem h1 hv₂)
  have heq : u₁ * ((u₂ - v₂) * (D : K)⁻¹) + (u₁ - v₁) * (D : K)⁻¹ * v₂ =
      (u₁ * u₂ - v₁ * v₂) * (D : K)⁻¹ := by ring
  rwa [heq] at hm

lemma pow_mod_step {a : K} {s : B} {D : ℕ} {g : K} (hg : g ∈ Osub a s)
    {ap e : ℕ} (hper : (g ^ (ap + e) - g ^ ap) * (D : K)⁻¹ ∈ Osub a s) :
    ∀ {n : ℕ}, ap ≤ n → (g ^ (n + e) - g ^ n) * (D : K)⁻¹ ∈ Osub a s := by
  intro n hn
  have hmul := (Osub a s).mul_mem ((Osub a s).pow_mem hg (n - ap)) hper
  have heq : g ^ (n - ap) * ((g ^ (ap + e) - g ^ ap) * (D : K)⁻¹) =
      (g ^ (n + e) - g ^ n) * (D : K)⁻¹ := by
    have h1 : n - ap + (ap + e) = n + e := by omega
    have h2 : n - ap + ap = n := by omega
    rw [← mul_assoc, mul_sub, ← pow_add, ← pow_add, h1, h2]
  rwa [heq] at hmul

lemma pow_reduce_mod {a : K} {s : B} {D : ℕ} {g : K} (hg : g ∈ Osub a s)
    {ap e : ℕ} (he : 1 ≤ e) (hper : (g ^ (ap + e) - g ^ ap) * (D : K)⁻¹ ∈ Osub a s) :
    ∀ (n : ℕ), ap ≤ n →
      (g ^ n - g ^ (ap + (n - ap) % e)) * (D : K)⁻¹ ∈ Osub a s := by
  intro n hn
  have hdiv : n = ap + (n - ap) % e + ((n - ap) / e) * e := by
    have := Nat.mod_add_div (n - ap) e
    rw [mul_comm] at this
    omega
  set q := (n - ap) / e
  set r := ap + (n - ap) % e
  have hr : ap ≤ r := by omega
  have hq : ∀ t : ℕ, (g ^ (r + t * e) - g ^ r) * (D : K)⁻¹ ∈ Osub a s := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      have hstep : (g ^ (r + t * e + e) - g ^ (r + t * e)) * (D : K)⁻¹ ∈ Osub a s :=
        pow_mod_step hg hper (by omega)
      have hsum := (Osub a s).add_mem hstep iht
      have heq : (g ^ (r + t * e + e) - g ^ (r + t * e)) * (D : K)⁻¹ +
          (g ^ (r + t * e) - g ^ r) * (D : K)⁻¹ =
          (g ^ (r + (t + 1) * e) - g ^ r) * (D : K)⁻¹ := by
        rw [Nat.add_mul, one_mul, ← add_assoc]; ring
      rwa [heq] at hsum
  simpa [← hdiv] using hq q

/-- Congruence invariance of `evL a (y * m, (y * m)⁻¹) p ∈ Osub a s` modulo `D · Osub a s`. -/
lemma evL_congruence_iff {a : K} {l : A} (hmin : minpoly ℚ a = pol l) {s : B}
    {p : P} {D : ℕ} (hD : 0 < D) {y m₁ m₂ : K} (hy0 : y ≠ 0) (hm₁0 : m₁ ≠ 0) (hm₂0 : m₂ ≠ 0)
    (twoSided : Bool)
    (hneg_cond : twoSided = false → ∀ t ∈ groupLaurent l p, 0 ≤ t.1)
    (hclearY : ∀ t ∈ groupLaurent l p, IsIntegral ℤ ((D : K) * val a t.2 * y ^ t.1))
    (hm₁O : m₁ ∈ Osub a s) (hm₂O : m₂ ∈ Osub a s)
    (hm₁i : twoSided = true → m₁⁻¹ ∈ Osub a s) (hm₂i : twoSided = true → m₂⁻¹ ∈ Osub a s)
    (hcong : (m₁ - m₂) * (D : K)⁻¹ ∈ Osub a s) :
    evL a (y * m₁, (y * m₁)⁻¹) p ∈ Osub a s ↔ evL a (y * m₂, (y * m₂)⁻¹) p ∈ Osub a s := by
  have hdiff : evL a (y * m₁, (y * m₁)⁻¹) p - evL a (y * m₂, (y * m₂)⁻¹) p ∈ Osub a s := by
    rw [evL_eq_sum_groupLaurent hmin p (mul_ne_zero hy0 hm₁0),
      evL_eq_sum_groupLaurent hmin p (mul_ne_zero hy0 hm₂0)]
    have hlist : ∀ L : List (ℤ × A),
        (∀ t ∈ L, (twoSided = false → 0 ≤ t.1) ∧ IsIntegral ℤ ((D : K) * val a t.2 * y ^ t.1)) →
        (L.map (fun t => val a t.2 * (y * m₁) ^ t.1)).sum -
        (L.map (fun t => val a t.2 * (y * m₂) ^ t.1)).sum ∈ Osub a s := by
      intro L hL
      induction L with
      | nil => simp
      | cons t L ih =>
        obtain ⟨ht_nn, ht_int⟩ := hL t (List.mem_cons_self ..)
        have hih := ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))
        have hterm : val a t.2 * (y * m₁) ^ t.1 - val a t.2 * (y * m₂) ^ t.1 ∈ Osub a s := by
          have hzpow : (m₁ ^ t.1 - m₂ ^ t.1) * (D : K)⁻¹ ∈ Osub a s := by
            cases hTS : twoSided
            · have hk : 0 ≤ t.1 := ht_nn hTS
              lift t.1 to ℕ using hk with k
              simpa [zpow_natCast] using pow_sub_div_mem hD hm₁O hm₂O hcong k
            · exact zpow_sub_div_mem hD hm₁0 hm₂0 hm₁O hm₂O (hm₁i hTS) (hm₂i hTS) hcong t.1
          have hmul := (Osub a s).mul_mem (Algebra.subset_adjoin (Set.mem_union_right _ ht_int)) hzpow
          have hD0 : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
          have heq : (D : K) * val a t.2 * y ^ t.1 * ((m₁ ^ t.1 - m₂ ^ t.1) * (D : K)⁻¹) =
              val a t.2 * (y * m₁) ^ t.1 - val a t.2 * (y * m₂) ^ t.1 := by
            rw [mul_zpow, mul_zpow]
            field_simp [hD0]
          rwa [heq] at hmul
        have hsum := (Osub a s).add_mem hterm hih
        simp only [List.map_cons, List.sum_cons]
        have heq : (val a t.2 * (y * m₁) ^ t.1 - val a t.2 * (y * m₂) ^ t.1) +
            ((L.map (fun t => val a t.2 * (y * m₁) ^ t.1)).sum -
             (L.map (fun t => val a t.2 * (y * m₂) ^ t.1)).sum) =
            (val a t.2 * (y * m₁) ^ t.1 + (L.map (fun t => val a t.2 * (y * m₁) ^ t.1)).sum) -
            (val a t.2 * (y * m₂) ^ t.1 + (L.map (fun t => val a t.2 * (y * m₂) ^ t.1)).sum) := by ring
        rwa [heq] at hsum
    exact hlist (groupLaurent l p) (fun t ht => ⟨fun h => hneg_cond h t ht, hclearY t ht⟩)
  constructor
  · intro h1
    have h2 := (Osub a s).sub_mem h1 hdiff
    have heq : evL a (y * m₁, (y * m₁)⁻¹) p -
        (evL a (y * m₁, (y * m₁)⁻¹) p - evL a (y * m₂, (y * m₂)⁻¹) p) =
        evL a (y * m₂, (y * m₂)⁻¹) p := by ring
    rwa [heq] at h2
  · intro h2
    have h1 := (Osub a s).add_mem hdiff h2
    have heq : (evL a (y * m₁, (y * m₁)⁻¹) p - evL a (y * m₂, (y * m₂)⁻¹) p) +
        evL a (y * m₂, (y * m₂)⁻¹) p = evL a (y * m₁, (y * m₁)⁻¹) p := by ring
    rwa [heq] at h1

/-- Orbit difference witness `U` for a periodic hit `x = y * m' * g^k` (`k ≥ ap`). -/
lemma orbit_witness_of_periodic {a : K} {l : A} (hmin : minpoly ℚ a = pol l) {s : B}
    {p : P} {D : ℕ} (hD : 0 < D) (twoSided : Bool)
    (hneg_cond : twoSided = false → ∀ t ∈ groupLaurent l p, 0 ≤ t.1)
    {y m' g : K} (hy0 : y ≠ 0) (hm'0 : m' ≠ 0) (hg0 : g ≠ 0)
    (hclearY : ∀ t ∈ groupLaurent l p, IsIntegral ℤ ((D : K) * val a t.2 * y ^ t.1))
    (hm'O : m' ∈ Osub a s) (hm'i : twoSided = true → m'⁻¹ ∈ Osub a s)
    (hgO : g ∈ Osub a s) (hgi : twoSided = true → g⁻¹ ∈ Osub a s)
    {ap e k : ℕ} (hk : ap ≤ k) (hap_two : twoSided = true → ap = 0)
    (hper : (g ^ (ap + e) - g ^ ap) * (D : K)⁻¹ ∈ Osub a s) :
    let x := y * (m' * g ^ k)
    let c := g ^ e
    ∃ U : List (K × K),
      (∀ t ∈ U, t.2 ∈ Osub a s ∧ t.1 * (t.2 - 1) ∈ Osub a s) ∧
      ∀ n : ℕ, evL a (x * c ^ n, (x * c ^ n)⁻¹) p = (U.map (fun t => t.1 * t.2 ^ n)).sum := by
  intro x c
  refine ⟨(groupLaurent l p).map (fun t => (val a t.2 * x ^ t.1, c ^ t.1)), ?_, ?_⟩
  · intro u hu
    rw [List.mem_map] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    have hcO : c ∈ Osub a s := (Osub a s).pow_mem hgO e
    have hci : twoSided = true → c⁻¹ ∈ Osub a s := fun hTS => by
      dsimp only [c]; rw [← inv_pow]; exact (Osub a s).pow_mem (hgi hTS) e
    have hmem2 : c ^ t.1 ∈ Osub a s := by
      cases hTS : twoSided
      · have hnn := hneg_cond hTS t ht
        lift t.1 to ℕ using hnn with j
        rw [zpow_natCast]; exact (Osub a s).pow_mem hcO j
      · cases t.1 with
        | ofNat j => change c ^ (j : ℤ) ∈ Osub a s; rw [zpow_natCast]; exact (Osub a s).pow_mem hcO j
        | negSucc j => rw [zpow_negSucc, ← inv_pow]; exact (Osub a s).pow_mem (hci hTS) (j + 1)
    refine ⟨hmem2, ?_⟩
    have hD0 : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hclear_t := Algebra.subset_adjoin (R := ℤ) (s := (↑(s.map (val a)).toFinset : Set K) ∪ {z : K | IsIntegral ℤ z})
      (Set.mem_union_right _ (hclearY t ht))
    cases hTS : twoSided
    · have hnn := hneg_cond hTS t ht
      lift t.1 to ℕ using hnn with j
      have hgk_step : (g ^ (k + e) - g ^ k) * (D : K)⁻¹ ∈ Osub a s := pow_mod_step hgO hper hk
      have hj : ((g ^ (k + e)) ^ j - (g ^ k) ^ j) * (D : K)⁻¹ ∈ Osub a s :=
        pow_sub_div_mem hD ((Osub a s).pow_mem hgO (k + e)) ((Osub a s).pow_mem hgO k) hgk_step j
      have hprod := (Osub a s).mul_mem hclear_t
        ((Osub a s).mul_mem ((Osub a s).pow_mem hm'O j) hj)
      have heq : (D : K) * val a t.2 * y ^ (j : ℤ) *
          (m' ^ j * (((g ^ (k + e)) ^ j - (g ^ k) ^ j) * (D : K)⁻¹)) =
          val a t.2 * x ^ (j : ℤ) * (c ^ (j : ℤ) - 1) := by
        simp only [zpow_natCast, x, c, mul_pow, pow_add]
        field_simp [hD0]
      rwa [heq] at hprod
    · have hap0 : ap = 0 := hap_two hTS
      rw [hap0, zero_add, pow_zero] at hper
      have hc0 : c ≠ 0 := pow_ne_zero e hg0
      have hz := zpow_sub_div_mem hD hc0 one_ne_zero hcO (Osub a s).one_mem (hci hTS)
        (by simpa using (Osub a s).one_mem) hper t.1
      have hm'_z : (m' * g ^ k) ^ t.1 ∈ Osub a s := by
        have hmkO : m' * g ^ k ∈ Osub a s := (Osub a s).mul_mem hm'O ((Osub a s).pow_mem hgO k)
        have hmki : (m' * g ^ k)⁻¹ ∈ Osub a s := by
          rw [mul_inv, ← inv_pow]; exact (Osub a s).mul_mem (hm'i hTS) ((Osub a s).pow_mem (hgi hTS) k)
        cases t.1 with
        | ofNat j => change (m' * g ^ k) ^ (j : ℤ) ∈ Osub a s; rw [zpow_natCast]; exact (Osub a s).pow_mem hmkO j
        | negSucc j => rw [zpow_negSucc, ← inv_pow]; exact (Osub a s).pow_mem hmki (j + 1)
      have hprod := (Osub a s).mul_mem hclear_t ((Osub a s).mul_mem hm'_z hz)
      have heq : (D : K) * val a t.2 * y ^ t.1 *
          ((m' * g ^ k) ^ t.1 * ((c ^ t.1 - 1 ^ t.1) * (D : K)⁻¹)) =
          val a t.2 * x ^ t.1 * (c ^ t.1 - 1) := by
        simp only [one_zpow, x, mul_zpow]
        field_simp [hD0]
      rwa [heq] at hprod
  · intro n
    have hx0 : x ≠ 0 := mul_ne_zero hy0 (mul_ne_zero hm'0 (pow_ne_zero k hg0))
    have hc0 : c ≠ 0 := pow_ne_zero e hg0
    rw [evL_eq_sum_groupLaurent hmin p (mul_ne_zero hx0 (pow_ne_zero n hc0)), List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, mul_zpow, ← zpow_natCast, ← zpow_mul, mul_comm t.1 (n : ℤ)]
    ring

end CongruenceAlgebra

/-! ## Finite generator expansion and Case 3 `Partrec` solver -/

/-- `(g, isNonTorsion, a_g, e_g, bound_g)` for each generator in `Gens`. -/
abbrev GenRec := A × Bool × ℕ × ℕ × ℕ

def expandOne (gr : GenRec) (acc : List (A × Option A)) : List (A × Option A) :=
  acc.flatMap fun p =>
    (List.range gr.2.2.2.2).map fun k =>
      (mulA p.1 (powA gr.1 k),
        match p.2 with
        | some c => some c
        | none => bif gr.2.1 && decide (gr.2.2.1 ≤ k) then some (powA gr.1 gr.2.2.2.1) else none)

def expandStep (gr : GenRec) (p : A × Option A) (k : ℕ) : A × Option A :=
  (mulA p.1 (powA gr.1 k),
    match p.2 with
    | some c => some c
    | none => bif gr.2.1 && decide (gr.2.2.1 ≤ k) then some (powA gr.1 gr.2.2.2.1) else none)

lemma expandStepC : Computable (fun w : (GenRec × (A × Option A)) × ℕ => expandStep w.1.1 w.1.2 w.2) := by
  have hval : Computable (fun w : (GenRec × (A × Option A)) × ℕ =>
      mulA w.1.2.1 (powA w.1.1.1 w.2)) :=
    (mulAC.comp (fst.comp (snd.comp fst)) (powAC.comp (fst.comp (fst.comp fst)) snd)).of_eq (fun _ => rfl)
  have hle : Computable (fun w : (GenRec × (A × Option A)) × ℕ => decide (w.1.1.2.2.1 ≤ w.2)) :=
    (Primrec.nat_le.decide.to_comp.comp (fst.comp (snd.comp (snd.comp (fst.comp fst)))) snd).of_eq (fun _ => rfl)
  have hcond : Computable (fun w : (GenRec × (A × Option A)) × ℕ =>
      w.1.1.2.1 && decide (w.1.1.2.2.1 ≤ w.2)) :=
    (Primrec.and.to_comp.comp (fst.comp (snd.comp (fst.comp fst))) hle).of_eq (fun _ => rfl)
  have hpowE0 : Computable (fun w : (GenRec × (A × Option A)) × ℕ =>
      powA w.1.1.1 w.1.1.2.2.2.1) :=
    (powAC.comp (fst.comp (fst.comp fst))
      (fst.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))).of_eq (fun _ => rfl)
  have hpowE : Computable (fun w : (GenRec × (A × Option A)) × ℕ =>
      some (powA w.1.1.1 w.1.1.2.2.2.1)) :=
    (option_some.comp hpowE0).of_eq (fun _ => rfl)
  have hnone_br : Computable (fun w : (GenRec × (A × Option A)) × ℕ =>
      bif w.1.1.2.1 && decide (w.1.1.2.2.1 ≤ w.2) then some (powA w.1.1.1 w.1.1.2.2.2.1) else none) :=
    (Computable.cond hcond hpowE (const (none : Option A))).of_eq (fun _ => rfl)
  have hwit : Computable (fun w : (GenRec × (A × Option A)) × ℕ =>
      match w.1.2.2 with
      | some c => some c
      | none => bif w.1.1.2.1 && decide (w.1.1.2.2.1 ≤ w.2) then some (powA w.1.1.1 w.1.1.2.2.2.1) else none) := by
    apply (option_casesOn (snd.comp (snd.comp fst)) hnone_br (option_some.comp snd).to₂).of_eq
    rintro ⟨⟨gr, ⟨x, o⟩⟩, k⟩; cases o <;> rfl
  exact (hval.pair hwit).of_eq (fun _ => rfl)

lemma expandOneC : Computable₂ expandOne := by
  have hrange : Computable (fun z : GenRec × (A × Option A) => List.range z.1.2.2.2.2) :=
    Primrec.list_range.to_comp.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  have hmap : Computable₂ (fun (gr : GenRec) (p : A × Option A) =>
      (List.range gr.2.2.2.2).map (expandStep gr p)) :=
    (mapC hrange expandStepC.to₂).of_eq (fun _ => rfl)
  have hb : Computable₂ (fun (u : GenRec × List (A × Option A)) (pr : (A × Option A) × List (A × Option A)) =>
      ((List.range u.1.2.2.2.2).map (expandStep u.1 pr.1)) ++ pr.2) :=
    (Primrec.list_append.to_comp.comp (hmap.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).of_eq (fun _ => rfl) |>.to₂
  have hfold : Computable₂ (fun (gr : GenRec) (acc : List (A × Option A)) =>
      acc.foldr (fun p r => ((List.range gr.2.2.2.2).map (expandStep gr p)) ++ r) []) :=
    (foldC snd (const ([] : List (A × Option A))) hb).of_eq (fun _ => rfl)
  exact hfold.of_eq (fun ⟨gr, acc⟩ => by
    induction acc with
    | nil => rfl
    | cons p acc ih => simp only [expandOne, List.flatMap_cons, List.foldr_cons]; exact congrArg₂ (· ++ ·) rfl ih)

def expandAll (reps : B) (gs : List GenRec) : List (A × Option A) :=
  gs.foldr expandOne (reps.map (fun y => (y, none)))

lemma expandAllC : Computable₂ expandAll := by
  have hbase : Computable (fun z : B × List GenRec => z.1.map (fun y => (y, (none : Option A)))) :=
    mapC fst (snd.pair (const none)).to₂
  exact foldC snd hbase (expandOneC.comp (fst.comp snd) (snd.comp snd)).to₂

def evalLaurentA (invA : A × A → A) (l : A) (p : P) (x : A) : A :=
  evalPolyA p x (invA (l, x))

lemma evalLaurentAC {invA : A × A → A} (cinv : Computable invA) :
    Computable (fun z : (A × P) × A => evalLaurentA invA z.1.1 z.1.2 z.2) := by
  have hxy : Computable (fun z : (A × P) × A => (z.2, invA (z.1.1, z.2))) :=
    snd.pair (cinv.comp ((fst.comp fst).pair snd))
  exact (evalPolyAC.comp hxy (snd.comp fst)).of_eq (fun _ => rfl)

def normOK (l : A) (b : Option A) (x : A) : Bool :=
  match b with
  | none => true
  | some t => eqA l (mulA x (sigmaEval t x)) [1]

lemma normOKC : Computable (fun z : (A × Option A) × A => normOK z.1.1 z.1.2 z.2) := by
  have hsome : Computable₂ (fun (z : (A × Option A) × A) (t : A) =>
      eqA z.1.1 (mulA z.2 (sigmaEval t z.2)) [1]) :=
    (eqAC.comp ((fst.comp (fst.comp fst)).pair
      ((mulAC.comp (snd.comp fst) (sigmaEvalC.comp snd (snd.comp fst))).pair (const [1])))).to₂
  apply (option_casesOn (snd.comp fst) (const true) hsome).of_eq
  rintro ⟨⟨l, b⟩, x⟩; cases b <;> rfl

/-- Specification of `GenRec` relative to `(l, s, σ, D, useNorm, twoSided)`. -/
def GenRecOK {K : Type} [Field K] [NumberField K] (a : K) (l : A) (s : B)
    (σ : K ≃ₐ[ℚ] K) (D : ℕ) (useNorm twoSided : Bool) (g : A) (gr : GenRec) : Prop :=
  gr.1 = g ∧
  gr.2.1 = isNotRootOfUnity l g ∧
  val a g ∈ targetMonoid a s σ useNorm twoSided ∧
  1 ≤ gr.2.2.2.1 ∧
  1 ≤ gr.2.2.2.2 ∧
  (gr.2.1 = false → (val a g) ^ gr.2.2.2.2 = 1) ∧
  (gr.2.1 = true →
    gr.2.2.2.2 = gr.2.2.1 + gr.2.2.2.1 ∧
    (twoSided = true → gr.2.2.1 = 0) ∧
    ((val a g) ^ (gr.2.2.1 + gr.2.2.2.1) - (val a g) ^ gr.2.2.1) * (D : K)⁻¹ ∈ Osub a s)

lemma expandAll_sound {K : Type} [Field K] [NumberField K] {a : K} {l : A}
    (hv : AffineParameter.valid a l) {s : B} {σ : K ≃ₐ[ℚ] K} {D : ℕ}
    {useNorm twoSided : Bool} (reps : B) (gs : List GenRec)
    (hgs : ∀ gr ∈ gs, GenRecOK a l s σ D useNorm twoSided gr.1 gr) :
    ∀ p ∈ expandAll reps gs,
      (∃ y ∈ reps, ∃ m ∈ targetMonoid a s σ useNorm twoSided, val a p.1 = val a y * m) ∧
      (∀ c, p.2 = some c →
        ∃ y ∈ reps, ∃ m' ∈ targetMonoid a s σ useNorm twoSided, ∃ gr ∈ gs,
          gr.2.1 = true ∧ ∃ k : ℕ, gr.2.2.1 ≤ k ∧
            val a p.1 = val a y * (m' * (val a gr.1) ^ k) ∧
            val a c = (val a gr.1) ^ gr.2.2.2.1) := by
  induction gs with
  | nil =>
    intro p hp
    simp only [expandAll, List.foldr_nil, List.mem_map] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    refine ⟨⟨y, hy, 1, (targetMonoid a s σ useNorm twoSided).one_mem, by simp⟩,
      fun c hc => by simp at hc⟩
  | cons gr gs ih =>
    have hgr := hgs gr (List.mem_cons_self ..)
    have hih := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    intro p hp
    simp only [expandAll, List.foldr_cons, expandOne, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨q, hq, k, hk, rfl⟩ := hp
    obtain ⟨⟨y, hy, m, hm, hqm⟩, hqw⟩ := hih q hq
    refine ⟨⟨y, hy, m * (val a gr.1) ^ k,
      (targetMonoid a s σ useNorm twoSided).mul_mem hm
        ((targetMonoid a s σ useNorm twoSided).pow_mem hgr.2.2.1 k),
      by rw [val_mulA, val_powA, hqm, mul_assoc]⟩, ?_⟩
    intro c hc
    cases hq2 : q.2 with
    | some c0 =>
      rw [hq2] at hc
      injection hc with hc_eq
      subst hc_eq
      obtain ⟨y0, hy0, m', hm', gr0, hgr0, hnt0, k0, hk0, hval0, hc0⟩ := hqw c0 hq2
      refine ⟨y0, hy0, m' * (val a gr.1) ^ k,
        (targetMonoid a s σ useNorm twoSided).mul_mem hm'
          ((targetMonoid a s σ useNorm twoSided).pow_mem hgr.2.2.1 k),
        gr0, List.mem_cons_of_mem _ hgr0, hnt0, k0, hk0, ?_, hc0⟩
      rw [val_mulA, val_powA, hval0]; ring
    | none =>
      rw [hq2] at hc
      dsimp only at hc
      cases hcond : gr.2.1 && decide (gr.2.2.1 ≤ k) with
      | true =>
        rw [hcond, Bool.cond_true] at hc
        injection hc with hc_eq
        subst hc_eq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        refine ⟨y, hy, m, hm, gr, List.mem_cons_self .., hcond.1, k, hcond.2, ?_, ?_⟩
        · rw [val_mulA, val_powA, hqm, mul_assoc]
        · rw [val_powA]
      | false =>
        rw [hcond, Bool.cond_false] at hc
        exact absurd hc (by simp)

/-- Completeness of `expandAll`: for any `y ∈ reps` and any `m` in the submonoid generated by
`gs.map (val a ∘ Prod.fst)`, there exists `(x', wit) ∈ expandAll reps gs` such that:
- `val a x' = val a y * m'` with `m' ∈ targetMonoid`,
- `(m - m') * (D : K)⁻¹ ∈ Osub a s`,
- if `wit = none`, then `m' = m` EXACTLY (so `val a x' = val a y * m`)! -/
lemma expandAll_complete {K : Type} [Field K] [NumberField K] {a : K} {l : A}
    {s : B} {σ : K ≃ₐ[ℚ] K} {D : ℕ} (hD : 0 < D)
    {useNorm twoSided : Bool} (reps : B) (gs : List GenRec)
    (hgs : ∀ gr ∈ gs, GenRecOK a l s σ D useNorm twoSided gr.1 gr)
    {y : A} (hy : y ∈ reps) {m : K}
    (hm : m ∈ Submonoid.closure (val a '' (gs.map Prod.fst).toFinset)) :
    ∃ p ∈ expandAll reps gs, ∃ m' ∈ targetMonoid a s σ useNorm twoSided,
      val a p.1 = val a y * m' ∧
      (m - m') * (D : K)⁻¹ ∈ Osub a s ∧
      (p.2 = none → m' = m) := by
  -- First express `m = ∏ (val a gr.1)^(e gr)` by induction on `gs`!
  have hprod : ∀ (L : List GenRec) (z : K),
      z ∈ Submonoid.closure (val a '' (L.map Prod.fst).toFinset) →
      ∃ exps : List ℕ, exps.length = L.length ∧
        z = (List.zipWith (fun (gr : GenRec) (k : ℕ) => (val a gr.1) ^ k) L exps).prod := by
    intro L z hz
    induction hz using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hg
      obtain ⟨gr, hgr, rfl⟩ := hg
      induction L with
      | nil => simp at hgr
      | cons g0 L ihL =>
        rcases List.mem_cons.mp hgr with rfl | hgr'
        · refine ⟨1 :: List.replicate L.length 0, by simp, ?_⟩
          simp only [List.zipWith_cons_cons, pow_one, List.prod_cons]
          have h1 : (List.zipWith (fun (gr : GenRec) (k : ℕ) => (val a gr.1) ^ k) L
              (List.replicate L.length 0)).prod = 1 := by
            clear ihL hgr
            induction L with
            | nil => simp
            | cons _ L' ih' => simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, pow_zero, List.prod_cons, one_mul]; exact ih'
          rw [h1, mul_one]
        · obtain ⟨exps, hlen, hval⟩ := ihL hgr'
          refine ⟨0 :: exps, by simp [hlen], ?_⟩
          simp [← hval]
    | one =>
      refine ⟨List.replicate L.length 0, by simp, ?_⟩
      induction L with
      | nil => simp
      | cons _ L' ih' =>
        rw [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, pow_zero, List.prod_cons, one_mul]
        exact ih'
    | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
      obtain ⟨e₁, hl₁, hv₁⟩ := ih₁
      obtain ⟨e₂, hl₂, hv₂⟩ := ih₂
      refine ⟨List.zipWith (· + ·) e₁ e₂, by simp [hl₁, hl₂], ?_⟩
      rw [hv₁, hv₂]
      clear hx₁ hx₂ hv₁ hv₂
      induction L generalizing e₁ e₂ with
      | nil => cases e₁ <;> cases e₂ <;> simp at hl₁ hl₂ ⊢
      | cons g0 L ihL =>
        cases e₁ with
        | nil => simp at hl₁
        | cons k₁ e₁' =>
          cases e₂ with
          | nil => simp at hl₂
          | cons k₂ e₂' =>
            simp only [List.length_cons, Nat.succ.injEq] at hl₁ hl₂
            simp only [List.zipWith_cons_cons, List.prod_cons, pow_add]
            rw [← ihL e₁' hl₁ e₂' hl₂]
            ring
  obtain ⟨exps, hlen, rfl⟩ := hprod gs m hm
  clear hm hprod
  -- Now induct on `gs` and `exps` together!
  induction gs generalizing exps with
  | nil =>
    cases exps with
    | nil =>
      refine ⟨(y, none), ?_, 1, (targetMonoid a s σ useNorm twoSided).one_mem, by simp, by simp, fun _ => rfl⟩
      simp only [expandAll, List.foldr_nil, List.mem_map]
      exact ⟨y, hy, rfl⟩
    | cons _ _ => simp at hlen
  | cons gr gs ih =>
    cases exps with
    | nil => simp at hlen
    | cons k exps' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hgr := hgs gr (List.mem_cons_self ..)
      obtain ⟨q, hq, m', hm', hqm', hcong', hnone'⟩ :=
        ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) exps' hlen
      set m_rest := (List.zipWith (fun (gr : GenRec) (k : ℕ) => (val a gr.1) ^ k) gs exps').prod
      have hm_rest_O : m_rest ∈ Osub a s := by
        have aux : ∀ (L : List GenRec) (es : List ℕ),
            (∀ g' ∈ L, val a g'.1 ∈ Osub a s) →
            (List.zipWith (fun (gr : GenRec) (k : ℕ) => (val a gr.1) ^ k) L es).prod ∈ Osub a s := by
          intro L es hL
          induction L generalizing es with
          | nil => simp [(Osub a s).one_mem]
          | cons g0 L' ihL =>
            cases es with
            | nil => simp [(Osub a s).one_mem]
            | cons e0 es' =>
              simp only [List.zipWith_cons_cons, List.prod_cons]
              exact (Osub a s).mul_mem ((Osub a s).pow_mem (hL g0 (List.mem_cons_self ..)) e0)
                (ihL es' (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')))
        exact aux gs exps' (fun g' hg' => (hgs g' (List.mem_cons_of_mem _ hg')).2.2.1.2.2.1)
      -- Reduce exponent `k` for `gr`:
      by_cases hnt : gr.2.1 = false
      · -- Torsion: `k' := k % gr.2.2.2.2`, exact equality!
        let k' := k % gr.2.2.2.2
        have hk'_lt : k' < gr.2.2.2.2 := Nat.mod_lt k hgr.2.2.2.2.1
        have hpow_eq : (val a gr.1) ^ k = (val a gr.1) ^ k' := by
          have hord := hgr.2.2.2.2.2.1 hnt
          conv_lhs => rw [← Nat.div_add_mod k gr.2.2.2.2, pow_add, pow_mul, hord, one_pow, one_mul]
        refine ⟨(mulA q.1 (powA gr.1 k'),
            match q.2 with
            | some c => some c
            | none => bif gr.2.1 && decide (gr.2.2.1 ≤ k') then some (powA gr.1 gr.2.2.2.1) else none),
          ?_, m' * (val a gr.1) ^ k',
          (targetMonoid a s σ useNorm twoSided).mul_mem hm'
            ((targetMonoid a s σ useNorm twoSided).pow_mem hgr.2.2.1 k'),
          ?_, ?_, ?_⟩
        · simp only [expandAll, List.foldr_cons, expandOne, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨q, hq, k', hk'_lt, rfl⟩
        · rw [val_mulA, val_powA, hqm', mul_assoc]
        · simp only [List.zipWith_cons_cons, List.prod_cons, hpow_eq]
          have h1 := (Osub a s).mul_mem ((Osub a s).pow_mem hgr.2.2.1.2.2.1 k') hcong'
          have heq : (val a gr.1) ^ k' * ((m_rest - m') * (D : K)⁻¹) =
              ((val a gr.1) ^ k' * m_rest - m' * (val a gr.1) ^ k') * (D : K)⁻¹ := by ring
          rwa [heq] at h1
        · intro hnone
          dsimp only at hnone
          have hq2 : q.2 = none := by
            cases hq2' : q.2 with
            | none => rfl
            | some _ => simp [hq2'] at hnone
          simp only [List.zipWith_cons_cons, List.prod_cons, hpow_eq, hnone' hq2, mul_comm]; rfl
      · -- Non-torsion: `gr.2.1 = true`
        have hnt_t : gr.2.1 = true := by cases h : gr.2.1 <;> simp_all
        obtain ⟨hbnd_eq, _, hper⟩ := hgr.2.2.2.2.2.2 hnt_t
        let k' := if k < gr.2.2.1 then k else gr.2.2.1 + (k - gr.2.2.1) % gr.2.2.2.1
        have hk'_lt : k' < gr.2.2.2.2 := by
          rw [hbnd_eq]
          dsimp only [k']
          split_ifs with hlt
          · omega
          · have := Nat.mod_lt (k - gr.2.2.1) hgr.2.2.2.1
            omega
        have hk'_cong : ((val a gr.1) ^ k - (val a gr.1) ^ k') * (D : K)⁻¹ ∈ Osub a s := by
          dsimp only [k']
          split_ifs with hlt
          · simp
          · exact pow_reduce_mod hgr.2.2.1.2.2.1 hgr.2.2.2.1 hper k (by omega)
        refine ⟨(mulA q.1 (powA gr.1 k'),
            match q.2 with
            | some c => some c
            | none => bif gr.2.1 && decide (gr.2.2.1 ≤ k') then some (powA gr.1 gr.2.2.2.1) else none),
          ?_, m' * (val a gr.1) ^ k',
          (targetMonoid a s σ useNorm twoSided).mul_mem hm'
            ((targetMonoid a s σ useNorm twoSided).pow_mem hgr.2.2.1 k'),
          ?_, ?_, ?_⟩
        · simp only [expandAll, List.foldr_cons, expandOne, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨q, hq, k', hk'_lt, rfl⟩
        · rw [val_mulA, val_powA, hqm', mul_assoc]
        · simp only [List.zipWith_cons_cons, List.prod_cons]
          have hcm := cong_mul_div_mem ((Osub a s).pow_mem hgr.2.2.1.2.2.1 k) hm'.2.2.1 hk'_cong hcong'
          have heq : ((val a gr.1) ^ k * m_rest - (val a gr.1) ^ k' * m') * (D : K)⁻¹ =
              ((val a gr.1) ^ k * m_rest - m' * (val a gr.1) ^ k') * (D : K)⁻¹ := by ring
          rwa [heq] at hcm
        · intro hnone
          dsimp only at hnone
          have hq2 : q.2 = none := by
            cases hq2' : q.2 with
            | none => rfl
            | some _ => simp [hq2'] at hnone
          have hk'_lt_a : k' < gr.2.2.1 := by
            rw [hq2] at hnone
            by_contra hge
            push_neg at hge
            simp [hnt_t, hge] at hnone
          have hk_eq : k' = k := by
            dsimp only [k'] at hk'_lt_a ⊢
            split_ifs at hk'_lt_a ⊢ with hlt
            · rfl
            · omega
          simp only [List.zipWith_cons_cons, List.prod_cons, hk_eq, hnone' hq2, mul_comm]; rfl

/-- Helper to extract the first `(x, some c)` from a list of hits, or return `some (hits.map Prod.fst)`. -/
def finishHits (hits : List (A × Option A)) : Option B × A × A :=
  match hits.find? (fun p => p.2.isSome) with
  | some (x, some c) => (none, x, c)
  | _ => (some (hits.map Prod.fst), [], [])

lemma finishHitsC : Computable finishHits := by
  -- Implement via foldr for easy `Computable` proof
  have hfold : Computable (fun hits : List (A × Option A) =>
      hits.foldr (fun (p : A × Option A) (r : Option (A × A)) =>
        match p.2 with
        | some c => some (p.1, c)
        | none => r) none) := by
    have hb : Computable₂ (fun (_ : List (A × Option A)) (pr : (A × Option A) × Option (A × A)) =>
        match pr.1.2 with
        | some c => some (pr.1.1, c)
        | none => pr.2) := by
      apply (option_casesOn (snd.comp (fst.comp snd)) (snd.comp snd)
        (option_some.comp ((fst.comp (fst.comp (snd.comp fst))).pair snd)).to₂).of_eq
      rintro ⟨_, ⟨⟨x, o⟩, r⟩⟩; cases o <;> rfl
    exact (foldC (Computable.id (α := List (A × Option A))) (const (none : Option (A × A))) hb).of_eq (fun _ => rfl)
  have hmap : Computable (fun hits : List (A × Option A) => hits.map Prod.fst) :=
    mapC Computable.id (fst.comp snd).to₂
  have hrun : Computable (fun hits : List (A × Option A) =>
      match hits.foldr (fun (p : A × Option A) (r : Option (A × A)) =>
        match p.2 with | some c => some (p.1, c) | none => r) none with
      | some xc => (none, xc.1, xc.2)
      | none => (some (hits.map Prod.fst), [], [])) := by
    apply (option_casesOn hfold
      ((option_some.comp hmap).pair (const ([], [])))
      ((const none).pair snd).to₂).of_eq
    intro hits
    cases hits.foldr (fun (p : A × Option A) (r : Option (A × A)) =>
      match p.2 with | some c => some (p.1, c) | none => r) none <;> rfl
  exact hrun.of_eq (fun hits => by
    -- Show foldr agrees with `finishHits`
    have aux : ∀ L : List (A × Option A),
        (match L.foldr (fun (p : A × Option A) (r : Option (A × A)) =>
          match p.2 with | some c => some (p.1, c) | none => r) none with
         | some xc => (none, xc.1, xc.2)
         | none => (some (hits.map Prod.fst), [], [])) =
        (match L.find? (fun p => p.2.isSome) with
         | some (x, some c) => (none, x, c)
         | _ => (some (hits.map Prod.fst), [], [])) := by
      intro L
      induction L with
      | nil => simp
      | cons p L ih =>
        obtain ⟨x, o⟩ := p
        cases o with
        | none => simpa using ih
        | some c => simp
    exact aux hits)

def zpowA (invA : A × A → A) (l x : A) (k : ℤ) : A :=
  match k with
  | Int.ofNat n => powA x n
  | Int.negSucc n => powA (invA (l, x)) (n + 1)

set_option maxHeartbeats 2000000 in
/-- The complete Case 3 `Partrec` solver (`(hasPos ∧ hasNeg) ∨ (b.isSome ∧ hasPos ∧ ¬hasNeg)`). -/
theorem case3Program :
    ∃ f : A × B × List P × Option A →. (Option B × A × A), Partrec f ∧
      ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), AffineParameter.valid a l →
        ∀ (s : B) (F : List P) (b : Option A) (σ : K ≃ₐ[ℚ] K),
          (∀ z : K, σ (σ z) = z) →
          (∀ t ∈ b, val a t = σ a ∧ σ a ≠ a) →
          ((hasPos l F = true ∧ hasNeg l F = true) ∨
           (b.isSome = true ∧ hasPos l F = true ∧ hasNeg l F = false)) →
          ∃ r ∈ f (l, s, F, b),
            let Y := {x : K | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧
              ∀ p ∈ F, evL a (x, x⁻¹) p ∈ Osub a s}
            (∀ w ∈ r.1, ∀ x : K, (x ∈ w.map (val a) ↔ x ∈ Y)) ∧
            (r.1 = none → let y := val a r.2.1; let c := val a r.2.2;
              y ∈ Y ∧ Function.Injective (fun n : ℕ => y * c ^ n) ∧
              (∀ n : ℕ, y * c ^ n ≠ 0 ∧ (b.isSome = true → (y * c ^ n) * σ (y * c ^ n) = 1)) ∧
              ∀ p ∈ F, ∃ U : List (K × K),
                (∀ t ∈ U, t.2 ∈ Osub a s ∧ t.1 * (t.2 - 1) ∈ Osub a s) ∧
                ∀ n : ℕ, evL a (y * c ^ n, (y * c ^ n)⁻¹) p = (U.map (fun t => t.1 * t.2 ^ n)).sum) := by
  obtain ⟨checkO, ccheckO, hcheckO⟩ := checkOProgram
  obtain ⟨clearAll, cclearAll, hclearAll⟩ := clearAllProgram
  obtain ⟨rootTable, crootTable, hrootTable⟩ := Conjectures.CenterManuscripts.FieldBoundedRootTable
  obtain ⟨unitMem, cunitMem, hunitMem⟩ := Conjectures.CenterManuscripts.UnitMembershipProgram
  obtain ⟨invA, cinvA, hinvA⟩ := Conjectures.CenterManuscripts.FieldPowerInverse
  obtain ⟨intTest, cintTest, hintTest⟩ := Conjectures.CenterManuscripts.FieldIntegralDecision
  -- Sub-program 1: find `D > 0` clearing all `c_k * y^k` for `y ∈ reps`, `p ∈ F`, `(k, c_k) ∈ groupLaurent l p`
  have czpowA : Computable (fun z : (A × A) × ℤ => zpowA invA z.1.1 z.1.2 z.2) := by
    have hneg : Computable (fun z : (A × A) × ℤ => decide (Encodable.encode z.2 % 2 = 1)) :=
      (primrec_int_isNeg.comp Primrec.snd).decide.to_comp
    have hpos : Computable (fun z : (A × A) × ℤ => powA z.1.2 z.2.natAbs) :=
      powAC.comp (snd.comp fst) (primrec_int_natAbs.to_comp.comp snd)
    have hnegv : Computable (fun z : (A × A) × ℤ => powA (invA (z.1.1, z.1.2)) z.2.natAbs) :=
      powAC.comp (cinvA.comp fst) (primrec_int_natAbs.to_comp.comp snd)
    apply (Computable.cond hneg hnegv hpos).of_eq
    rintro ⟨⟨l, x⟩, k⟩
    cases k with
    | ofNat n =>
      change (bif decide (Encodable.encode (Int.ofNat n) % 2 = 1) then _ else _) = _
      rw [int_encode_ofNat]
      simp [zpowA]
    | negSucc n =>
      change (bif decide (Encodable.encode (Int.negSucc n) % 2 = 1) then _ else _) = _
      rw [int_encode_negSucc]
      simp [zpowA]
  have val_zpowA : ∀ {K : Type} [Field K] [NumberField K] {a : K} {l : A},
      AffineParameter.valid a l → ∀ (x : A), val a x ≠ 0 → ∀ k : ℤ,
      val a (zpowA invA l x k) = (val a x) ^ k := by
    intro K _ _ a l hv x hx k
    cases k with
    | ofNat n => simp [zpowA, val_powA, zpow_natCast]
    | negSucc n =>
      have hi : val a (invA (l, x)) = (val a x)⁻¹ := eq_inv_of_mul_eq_one_right (hinvA K a l hv x hx).1
      simp [zpowA, val_powA, hi, zpow_negSucc, inv_pow]
  let testD : (A × List P × B) → ℕ → Bool := fun inp D =>
    decide (0 < D) &&
    inp.2.2.all (fun y => inp.2.1.all (fun p =>
      (groupLaurent inp.1 p).all (fun t =>
        intTest (inp.1, mulA (numA D) (mulA t.2 (zpowA invA inp.1 y t.1))))))
  have ctestD : Computable₂ testD := by
    have h1 : Computable (fun z : (A × List P × B) × ℕ => decide (0 < z.2)) :=
      (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).decide.to_comp
    have h4 : Computable₂ (fun (w : (((A × List P × B) × ℕ) × A) × P) (t : ℤ × A) =>
        intTest (w.1.1.1.1, mulA (numA w.1.1.2) (mulA t.2 (zpowA invA w.1.1.1.1 w.1.2 t.1)))) := by
      have hl : Computable (fun u : ((((A × List P × B) × ℕ) × A) × P) × (ℤ × A) => u.1.1.1.1.1) :=
        fst.comp (fst.comp (fst.comp (fst.comp fst)))
      have hD : Computable (fun u : ((((A × List P × B) × ℕ) × A) × P) × (ℤ × A) => numA u.1.1.1.2) :=
        numAC.comp (snd.comp (fst.comp (fst.comp fst)))
      have hy : Computable (fun u : ((((A × List P × B) × ℕ) × A) × P) × (ℤ × A) => u.1.1.2) :=
        snd.comp (fst.comp fst)
      have hzp : Computable (fun u : ((((A × List P × B) × ℕ) × A) × P) × (ℤ × A) =>
          zpowA invA u.1.1.1.1.1 u.1.1.2 u.2.1) :=
        (czpowA.comp ((hl.pair hy).pair (fst.comp snd))).of_eq (fun _ => rfl)
      have hmul1 : Computable (fun u : ((((A × List P × B) × ℕ) × A) × P) × (ℤ × A) =>
          mulA u.2.2 (zpowA invA u.1.1.1.1.1 u.1.1.2 u.2.1)) :=
        (mulAC.comp (snd.comp snd) hzp).of_eq (fun _ => rfl)
      have hmul2 : Computable (fun u : ((((A × List P × B) × ℕ) × A) × P) × (ℤ × A) =>
          mulA (numA u.1.1.1.2) (mulA u.2.2 (zpowA invA u.1.1.1.1.1 u.1.1.2 u.2.1))) :=
        (mulAC.comp hD hmul1).of_eq (fun _ => rfl)
      have harg : Computable (fun u : ((((A × List P × B) × ℕ) × A) × P) × (ℤ × A) =>
          (u.1.1.1.1.1, mulA (numA u.1.1.1.2) (mulA u.2.2 (zpowA invA u.1.1.1.1.1 u.1.1.2 u.2.1)))) :=
        hl.pair hmul2
      exact (cintTest.comp harg).of_eq (fun _ => rfl) |>.to₂
    have hgl3 : Computable (fun w : (((A × List P × B) × ℕ) × A) × P => groupLaurent w.1.1.1.1 w.2) :=
      groupLaurentC.comp (fst.comp (fst.comp (fst.comp fst))) snd
    have h3 : Computable₂ (fun (w : ((A × List P × B) × ℕ) × A) (p : P) =>
        (groupLaurent w.1.1.1 p).all (fun t =>
          intTest (w.1.1.1, mulA (numA w.1.2) (mulA t.2 (zpowA invA w.1.1.1 w.2 t.1))))) :=
      (allC hgl3 h4).of_eq (fun _ => rfl)
    have hlp2 : Computable (fun w : ((A × List P × B) × ℕ) × A => w.1.1.2.1) :=
      fst.comp (snd.comp (fst.comp fst))
    have h2 : Computable₂ (fun (z : (A × List P × B) × ℕ) (y : A) =>
        z.1.2.1.all (fun p => (groupLaurent z.1.1 p).all (fun t =>
          intTest (z.1.1, mulA (numA z.2) (mulA t.2 (zpowA invA z.1.1 y t.1)))))) :=
      (allC hlp2 h3).of_eq (fun _ => rfl)
    have hreps1 : Computable (fun z : (A × List P × B) × ℕ => z.1.2.2) :=
      snd.comp (snd.comp fst)
    have hall1 : Computable (fun z : (A × List P × B) × ℕ =>
        z.1.2.2.all (fun y => z.1.2.1.all (fun p => (groupLaurent z.1.1 p).all (fun t =>
          intTest (z.1.1, mulA (numA z.2) (mulA t.2 (zpowA invA z.1.1 y t.1))))))) :=
      (allC hreps1 h2).of_eq (fun _ => rfl)
    exact (Primrec.and.to_comp.comp h1 hall1).of_eq (fun _ => rfl)
  obtain ⟨findD, cfindD, hfindD⟩ := FieldSysCommon.search ctestD
  -- Sub-program 2: for a non-torsion generator `g`, find `(ap, e)` with `(g^(ap+e) - g^ap) / D ∈ O a s`
  -- Encoded via `n : ℕ` where `ap := if twoSided then 0 else n.unpair.1`, `e := (if twoSided then n else n.unpair.2) + 1`.
  let invNatQ (D : ℕ) : A := [mkRatSafe (1, D)]
  have cinvNatQC : Computable invNatQ :=
    list_cons.comp (primrec_mkRatSafe.to_comp.comp ((const (1 : ℤ)).pair Computable.id)) (const [])
  have val_invNatQ : ∀ {K : Type} [Field K] [NumberField K] (a : K) {D : ℕ}, 0 < D →
      val a (invNatQ D) = (D : K)⁻¹ := by
    intro K _ _ a D hD
    have hgood : 0 < D ∧ (1 : ℤ).natAbs.Coprime D := ⟨hD, by simp⟩
    have hmk : mkRatSafe (1, D) = (D : ℚ)⁻¹ := by
      rw [mkRatSafe_eq_div hgood]; simp [one_div]
    simp [invNatQ, hmk, val, pol]
  let testPer : ((A × B × ℕ × Bool) × A) × ℕ →. Bool := fun z =>
    let l := z.1.1.1
    let s := z.1.1.2.1
    let D := z.1.1.2.2.1
    let twoS := z.1.1.2.2.2
    let g := z.1.2
    let ap := if twoS then 0 else z.2.unpair.1
    let e := (if twoS then z.2 else z.2.unpair.2) + 1
    checkO (l, s, mulA (subA (powA g (ap + e)) (powA g ap)) (invNatQ D))
  have ctestPer : Partrec testPer := by
    have htwo : Computable (fun z : ((A × B × ℕ × Bool) × A) × ℕ => z.1.1.2.2.2) :=
      snd.comp (snd.comp (snd.comp (fst.comp fst)))
    have hap : Computable (fun z : ((A × B × ℕ × Bool) × A) × ℕ =>
        if z.1.1.2.2.2 then 0 else z.2.unpair.1) := by
      apply (Computable.cond htwo (const 0)
        (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp snd))).of_eq
      intro z; cases z.1.1.2.2.2 <;> rfl
    have he : Computable (fun z : ((A × B × ℕ × Bool) × A) × ℕ =>
        (if z.1.1.2.2.2 then z.2 else z.2.unpair.2) + 1) := by
      have h0 : Computable (fun z : ((A × B × ℕ × Bool) × A) × ℕ =>
          if z.1.1.2.2.2 then z.2 else z.2.unpair.2) := by
        apply (Computable.cond htwo snd
          (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp snd))).of_eq
        intro z; cases z.1.1.2.2.2 <;> rfl
      exact Primrec.succ.to_comp.comp h0
    have hl : Computable (fun z : ((A × B × ℕ × Bool) × A) × ℕ => z.1.1.1) :=
      fst.comp (fst.comp fst)
    have hs : Computable (fun z : ((A × B × ℕ × Bool) × A) × ℕ => z.1.1.2.1) :=
      fst.comp (snd.comp (fst.comp fst))
    have hD : Computable (fun z : ((A × B × ℕ × Bool) × A) × ℕ => z.1.1.2.2.1) :=
      fst.comp (snd.comp (snd.comp (fst.comp fst)))
    have hg : Computable (fun z : ((A × B × ℕ × Bool) × A) × ℕ => z.1.2) :=
      snd.comp fst
    have harg : Computable (fun z : ((A × B × ℕ × Bool) × A) × ℕ =>
        mulA (subA (powA z.1.2 ((if z.1.1.2.2.2 then 0 else z.2.unpair.1) +
            ((if z.1.1.2.2.2 then z.2 else z.2.unpair.2) + 1)))
          (powA z.1.2 (if z.1.1.2.2.2 then 0 else z.2.unpair.1))) (invNatQ z.1.1.2.2.1)) :=
      mulAC.comp (subAC.comp (powAC.comp hg (Primrec.nat_add.to_comp.comp hap he))
        (powAC.comp hg hap)) (cinvNatQC.comp hD)
    exact ccheckO.comp (hl.pair (hs.pair harg))
  obtain ⟨findPer, cfindPer, hfindPer⟩ := RepTest.findP ctestPer
  -- Build GenRec for each `g ∈ Gens`
  let mkGenRec : (A × B × ℕ × Bool) × A →. GenRec := fun z =>
    let l := z.1.1
    let twoS := z.1.2.2.2
    let g := z.2
    if isNotRootOfUnity l g then
      (findPer z).map fun n =>
        let ap := if twoS then 0 else n.unpair.1
        let e := (if twoS then n else n.unpair.2) + 1
        (g, true, ap, e, ap + e)
    else
      Part.some (g, false, 0, 1, rootOrder l g)
  have cmkGenRec : Partrec mkGenRec := by
    have hcond : Computable (fun z : (A × B × ℕ × Bool) × A => isNotRootOfUnity z.1.1 z.2) :=
      isNotRootOfUnityC.comp (fst.comp fst) snd
    have htr : Partrec (fun z : (A × B × ℕ × Bool) × A =>
        (findPer z).map fun n =>
          let ap := if z.1.2.2.2 then 0 else n.unpair.1
          let e := (if z.1.2.2.2 then n else n.unpair.2) + 1
          (z.2, true, ap, e, ap + e)) := by
      have htwo : Computable (fun w : ((A × B × ℕ × Bool) × A) × ℕ => w.1.1.2.2.2) :=
        snd.comp (snd.comp (snd.comp (fst.comp fst)))
      have hap : Computable (fun w : ((A × B × ℕ × Bool) × A) × ℕ =>
          if w.1.1.2.2.2 then 0 else w.2.unpair.1) := by
        apply (Computable.cond htwo (const 0)
          (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp snd))).of_eq
        intro w; cases w.1.1.2.2.2 <;> rfl
      have he : Computable (fun w : ((A × B × ℕ × Bool) × A) × ℕ =>
          (if w.1.1.2.2.2 then w.2 else w.2.unpair.2) + 1) := by
        have h0 : Computable (fun w : ((A × B × ℕ × Bool) × A) × ℕ =>
            if w.1.1.2.2.2 then w.2 else w.2.unpair.2) := by
          apply (Computable.cond htwo snd
            (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp snd))).of_eq
          intro w; cases w.1.1.2.2.2 <;> rfl
        exact Primrec.succ.to_comp.comp h0
      have hout : Computable₂ (fun (z : (A × B × ℕ × Bool) × A) (n : ℕ) =>
          let ap := if z.1.2.2.2 then 0 else n.unpair.1
          let e := (if z.1.2.2.2 then n else n.unpair.2) + 1
          (z.2, true, ap, e, ap + e)) :=
        ((snd.comp fst).pair ((const true).pair
          (hap.pair (he.pair (Primrec.nat_add.to_comp.comp hap he))))).to₂
      exact cfindPer.map hout
    have hfl : Partrec (fun z : (A × B × ℕ × Bool) × A =>
        Part.some (z.2, false, 0, 1, rootOrder z.1.1 z.2)) :=
      ((snd.pair ((const false).pair ((const 0).pair ((const 1).pair
        (rootOrderC.comp (fst.comp fst) snd)))))).partrec
    exact (Partrec.cond hcond htr hfl).of_eq (fun z => by
      dsimp only [mkGenRec]; cases isNotRootOfUnity z.1.1 z.2 <;> rfl)
  -- Sub-program 3: filter `Reps` to `Gens` (check `g ∈ O a s`, and `g⁻¹ ∈ O a s` if `twoSided`)
  let testGen : (A × B × Bool) × A →. Bool := fun z =>
    let l := z.1.1
    let s := z.1.2.1
    let twoS := z.1.2.2
    let g := z.2
    if twoS then both (fun w : (A × B × Bool) × A => checkO (w.1.1, w.1.2.1, w.2))
        (fun w : (A × B × Bool) × A => checkO (w.1.1, w.1.2.1, invA (w.1.1, w.2))) z
    else checkO (l, s, g)
  have ctestGen : Partrec testGen := by
    have hl : Computable (fun z : (A × B × Bool) × A => z.1.1) := fst.comp fst
    have hs : Computable (fun z : (A × B × Bool) × A => z.1.2.1) := fst.comp (snd.comp fst)
    have h1 : Partrec (fun z : (A × B × Bool) × A => checkO (z.1.1, z.1.2.1, z.2)) :=
      ccheckO.comp (hl.pair (hs.pair snd))
    have h2 : Partrec (fun z : (A × B × Bool) × A => checkO (z.1.1, z.1.2.1, invA (z.1.1, z.2))) :=
      ccheckO.comp (hl.pair (hs.pair (cinvA.comp (hl.pair snd))))
    exact (Partrec.cond (snd.comp (snd.comp fst)) (bothP h1 h2) h1).of_eq (fun z => by
      dsimp only [testGen]; cases z.1.2.2 <;> rfl)
  -- Sub-program 4: test `x ∈ Y` (`∀ p ∈ F, checkO (l, s, evalLaurentA invA l p x)`)
  let testInY : (A × B × List P) × (A × Option A) →. Bool :=
    allL (fun z : (A × B × List P) × (A × Option A) => z.1.2.2)
      (fun w : ((A × B × List P) × (A × Option A)) × P =>
        checkO (w.1.1.1, w.1.1.2.1, evalLaurentA invA w.1.1.1 w.2 w.1.2.1))
  have ctestInY : Partrec testInY := by
    have hxs : Computable (fun z : (A × B × List P) × (A × Option A) => z.1.2.2) :=
      snd.comp (snd.comp fst)
    have hevArg : Computable (fun w : ((A × B × List P) × (A × Option A)) × P =>
        ((w.1.1.1, w.2), w.1.2.1)) :=
      ((fst.comp (fst.comp fst)).pair snd).pair (fst.comp (snd.comp fst))
    have hev : Computable (fun w : ((A × B × List P) × (A × Option A)) × P =>
        evalLaurentA invA w.1.1.1 w.2 w.1.2.1) :=
      ((evalLaurentAC cinvA).comp hevArg).of_eq (fun _ => rfl)
    have hchkArg : Computable (fun w : ((A × B × List P) × (A × Option A)) × P =>
        (w.1.1.1, w.1.1.2.1, evalLaurentA invA w.1.1.1 w.2 w.1.2.1)) :=
      (fst.comp (fst.comp fst)).pair ((fst.comp (snd.comp (fst.comp fst))).pair hev)
    have hf : Partrec (fun w : ((A × B × List P) × (A × Option A)) × P =>
        checkO (w.1.1.1, w.1.1.2.1, evalLaurentA invA w.1.1.1 w.2 w.1.2.1)) :=
      (ccheckO.comp hchkArg).of_eq (fun _ => rfl)
    exact (allP hxs hf).of_eq (fun _ => rfl)
  -- Assemble the full Case 3 `Partrec` function!
  let Inp := A × B × List P × Option A
  let mkReps : (Inp × (ℕ × ℕ)) × B → B := fun z =>
    let l := z.1.1.1
    let b := z.1.1.2.2.2
    let β := z.1.2.1 * z.1.2.2
    z.2.filter (fun x => unitMem (l, numA β, x) && normOK l b x)
  have cmkReps : Computable mkReps := by
    have huArg : Computable (fun w : (Inp × (ℕ × ℕ)) × A =>
        (w.1.1.1, numA (w.1.2.1 * w.1.2.2), w.2)) :=
      (fst.comp (fst.comp fst)).pair
        ((numAC.comp (Primrec.nat_mul.to_comp.comp (fst.comp (snd.comp fst))
          (snd.comp (snd.comp fst)))).pair snd)
    have h1 : Computable (fun w : (Inp × (ℕ × ℕ)) × A =>
        unitMem (w.1.1.1, numA (w.1.2.1 * w.1.2.2), w.2)) :=
      (cunitMem.comp huArg).of_eq (fun _ => rfl)
    have hnArg : Computable (fun w : (Inp × (ℕ × ℕ)) × A =>
        ((w.1.1.1, w.1.1.2.2.2), w.2)) :=
      ((fst.comp (fst.comp fst)).pair
        (snd.comp (snd.comp (snd.comp (fst.comp fst))))).pair snd
    have h2 : Computable (fun w : (Inp × (ℕ × ℕ)) × A =>
        normOK w.1.1.1 w.1.1.2.2.2 w.2) :=
      (normOKC.comp hnArg).of_eq (fun _ => rfl)
    have hpred : Computable₂ (fun (u : Inp × (ℕ × ℕ)) (x : A) =>
        unitMem (u.1.1, numA (u.2.1 * u.2.2), x) && normOK u.1.1 u.1.2.2.2 x) :=
      (Primrec.and.to_comp.comp h1 h2).of_eq (fun _ => rfl) |>.to₂
    have hb : Computable₂ (fun (z : (Inp × (ℕ × ℕ)) × B) (xr : A × B) =>
        bif unitMem (z.1.1.1, numA (z.1.2.1 * z.1.2.2), xr.1) && normOK z.1.1.1 z.1.1.2.2.2 xr.1
        then xr.1 :: xr.2 else xr.2) :=
      (Computable.cond (hpred.comp (fst.comp fst) (fst.comp snd))
        (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)).of_eq (fun _ => rfl) |>.to₂
    have hfold : Computable (fun z : (Inp × (ℕ × ℕ)) × B =>
        z.2.foldr (fun x r =>
          bif unitMem (z.1.1.1, numA (z.1.2.1 * z.1.2.2), x) && normOK z.1.1.1 z.1.1.2.2.2 x
          then x :: r else r) []) :=
      (foldC snd (const ([] : B)) hb).of_eq (fun _ => rfl)
    exact hfold.of_eq (fun ⟨u, L⟩ => by
      dsimp only [mkReps]
      induction L with
      | nil => rfl
      | cons x L ih =>
        simp only [List.filter_cons, List.foldr_cons]
        cases h : unitMem (u.1.1, numA (u.2.1 * u.2.2), x) && normOK u.1.1 u.1.2.2.2 x <;>
          simp only [Bool.cond_true, Bool.cond_false, ite_true, ite_false, Bool.false_eq_true, ih])
  let run : Inp →. (Option B × A × A) := fun inp =>
    let l := inp.1
    let s := inp.2.1
    let F := inp.2.2.1
    let twoS := hasNeg l F
    (clearAll (l, s, F)).bind fun dsdF =>
      let Bnat := heightBound l.length (UnitClassRegulatorMajorantAux.majorant l) dsdF.1 dsdF.2
      (rootTable (l, UnitAnn.cap (2 * Bnat))).bind fun tbl =>
        let reps := mkReps ((inp, dsdF), tbl)
        (partFilterL (fun z : (A × B × Bool) × B => z.2)
          (fun w => testGen (w.1.1, w.2)) ((l, s, twoS), reps)).bind fun gens =>
          (findD (l, F, reps)).bind fun D =>
            (partMapL (fun z : (A × B × ℕ × Bool) × B => z.2)
              (fun w => mkGenRec (w.1.1, w.2)) ((l, s, D, twoS), gens)).bind fun grecs =>
              let cands := expandAll reps grecs
              (partFilterL (fun z : (A × B × List P) × List (A × Option A) => z.2)
                (fun w => testInY (w.1.1, w.2)) ((l, s, F), cands)).map finishHits
  -- Prove `Partrec run` cleanly step-by-step
  have crun : Partrec run := by
    have hclearP : Partrec (fun inp : Inp => clearAll (inp.1, inp.2.1, inp.2.2.1)) :=
      cclearAll.comp (fst.pair ((fst.comp snd).pair (fst.comp (snd.comp snd))))
    have hBnat : Computable (fun z : Inp × (ℕ × ℕ) =>
        UnitAnn.cap (2 * heightBound z.1.1.length
          (UnitClassRegulatorMajorantAux.majorant z.1.1) z.2.1 z.2.2)) := by
      have hl : Computable (fun z : Inp × (ℕ × ℕ) => z.1.1) := fst.comp fst
      have hlen : Computable (fun z : Inp × (ℕ × ℕ) => z.1.1.length) :=
        (Primrec.list_length.to_comp.comp hl).of_eq (fun _ => rfl)
      have hmaj : Computable (fun z : Inp × (ℕ × ℕ) => UnitClassRegulatorMajorantAux.majorant z.1.1) :=
        (UnitClassRegulatorMajorantAux.prim_majorant.to_comp.comp hl).of_eq (fun _ => rfl)
      have hhb : Computable (fun z : Inp × (ℕ × ℕ) =>
          heightBound z.1.1.length (UnitClassRegulatorMajorantAux.majorant z.1.1) z.2.1 z.2.2) :=
        (heightBound_prim.to_comp.comp ((hlen.pair hmaj).pair snd)).of_eq (fun _ => rfl)
      have h2hb : Computable (fun z : Inp × (ℕ × ℕ) =>
          2 * heightBound z.1.1.length (UnitClassRegulatorMajorantAux.majorant z.1.1) z.2.1 z.2.2) :=
        (Primrec.nat_mul.to_comp.comp (const 2) hhb).of_eq (fun _ => rfl)
      exact (UnitAnn.prim.to_comp.comp h2hb).of_eq (fun _ => rfl)
    have hstep5 : Partrec (fun z : ((((Inp × (ℕ × ℕ)) × B) × B) × ℕ) × List GenRec =>
        (partFilterL (fun u : (A × B × List P) × List (A × Option A) => u.2)
          (fun w => testInY (w.1.1, w.2))
          ((z.1.1.1.1.1.1, z.1.1.1.1.1.2.1, z.1.1.1.1.1.2.2.1),
            expandAll (mkReps (z.1.1.1.1, z.1.1.1.2)) z.2)).map finishHits) := by
      have hpf : Partrec (partFilterL (fun u : (A × B × List P) × List (A × Option A) => u.2)
          (fun w => testInY (w.1.1, w.2))) :=
        partFilterP snd (ctestInY.comp ((fst.comp fst).pair snd))
      have hinp : Computable (fun z : ((((Inp × (ℕ × ℕ)) × B) × B) × ℕ) × List GenRec => z.1.1.1.1.1) :=
        fst.comp (fst.comp (fst.comp (fst.comp fst)))
      have hcands : Computable (fun z : ((((Inp × (ℕ × ℕ)) × B) × B) × ℕ) × List GenRec =>
          expandAll (mkReps (z.1.1.1.1, z.1.1.1.2)) z.2) :=
        (expandAllC.comp ((cmkReps.comp (fst.comp (fst.comp fst))).of_eq (fun _ => rfl)) snd).of_eq (fun _ => rfl)
      exact (hpf.comp (((fst.comp hinp).pair ((fst.comp (snd.comp hinp)).pair
        (fst.comp (snd.comp (snd.comp hinp))))).pair hcands)).map (finishHitsC.comp snd).to₂
    have hstep4 : Partrec (fun z : (((Inp × (ℕ × ℕ)) × B) × B) × ℕ =>
        (partMapL (fun u : (A × B × ℕ × Bool) × B => u.2)
          (fun w => mkGenRec (w.1.1, w.2))
          ((z.1.1.1.1.1, z.1.1.1.1.2.1, z.2, hasNeg z.1.1.1.1.1 z.1.1.1.1.2.2.1), z.1.2)).bind
          fun grecs =>
            (partFilterL (fun u : (A × B × List P) × List (A × Option A) => u.2)
              (fun w => testInY (w.1.1, w.2))
              ((z.1.1.1.1.1, z.1.1.1.1.2.1, z.1.1.1.1.2.2.1),
                expandAll (mkReps (z.1.1.1, z.1.1.2)) grecs)).map finishHits) := by
      have hpm : Partrec (partMapL (fun u : (A × B × ℕ × Bool) × B => u.2)
          (fun w => mkGenRec (w.1.1, w.2))) :=
        partMapP snd (cmkGenRec.comp ((fst.comp fst).pair snd))
      have hinp : Computable (fun z : (((Inp × (ℕ × ℕ)) × B) × B) × ℕ => z.1.1.1.1) :=
        fst.comp (fst.comp (fst.comp fst))
      have harg : Computable (fun z : (((Inp × (ℕ × ℕ)) × B) × B) × ℕ =>
          ((z.1.1.1.1.1, z.1.1.1.1.2.1, z.2, hasNeg z.1.1.1.1.1 z.1.1.1.1.2.2.1), z.1.2)) :=
        ((fst.comp hinp).pair ((fst.comp (snd.comp hinp)).pair
          (snd.pair (hasNegC.comp (fst.comp hinp) (fst.comp (snd.comp (snd.comp hinp))))))).pair
          (snd.comp fst)
      exact Partrec.bind (hpm.comp harg) hstep5.to₂
    have hstep3 : Partrec (fun z : ((Inp × (ℕ × ℕ)) × B) × B =>
        (findD (z.1.1.1.1, z.1.1.1.2.2.1, mkReps z.1)).bind fun D =>
          (partMapL (fun u : (A × B × ℕ × Bool) × B => u.2)
            (fun w => mkGenRec (w.1.1, w.2))
            ((z.1.1.1.1, z.1.1.1.2.1, D, hasNeg z.1.1.1.1 z.1.1.1.2.2.1), z.2)).bind fun grecs =>
            (partFilterL (fun u : (A × B × List P) × List (A × Option A) => u.2)
              (fun w => testInY (w.1.1, w.2))
              ((z.1.1.1.1, z.1.1.1.2.1, z.1.1.1.2.2.1),
                expandAll (mkReps z.1) grecs)).map finishHits) := by
      have hinp : Computable (fun z : ((Inp × (ℕ × ℕ)) × B) × B => z.1.1.1) := fst.comp (fst.comp fst)
      exact Partrec.bind (cfindD.comp ((fst.comp hinp).pair
        ((fst.comp (snd.comp (snd.comp hinp))).pair (cmkReps.comp fst)))) hstep4.to₂
    have hstep2 : Partrec (fun z : (Inp × (ℕ × ℕ)) × B =>
        (partFilterL (fun u : (A × B × Bool) × B => u.2)
          (fun w => testGen (w.1.1, w.2))
          ((z.1.1.1, z.1.1.2.1, hasNeg z.1.1.1 z.1.1.2.2.1), mkReps z)).bind fun gens =>
          (findD (z.1.1.1, z.1.1.2.2.1, mkReps z)).bind fun D =>
            (partMapL (fun u : (A × B × ℕ × Bool) × B => u.2)
              (fun w => mkGenRec (w.1.1, w.2))
              ((z.1.1.1, z.1.1.2.1, D, hasNeg z.1.1.1 z.1.1.2.2.1), gens)).bind fun grecs =>
              (partFilterL (fun u : (A × B × List P) × List (A × Option A) => u.2)
                (fun w => testInY (w.1.1, w.2))
                ((z.1.1.1, z.1.1.2.1, z.1.1.2.2.1),
                  expandAll (mkReps z) grecs)).map finishHits) := by
      have hpf : Partrec (partFilterL (fun u : (A × B × Bool) × B => u.2)
          (fun w => testGen (w.1.1, w.2))) :=
        partFilterP snd (ctestGen.comp ((fst.comp fst).pair snd))
      have hinp : Computable (fun z : (Inp × (ℕ × ℕ)) × B => z.1.1) := fst.comp fst
      have harg : Computable (fun z : (Inp × (ℕ × ℕ)) × B =>
          ((z.1.1.1, z.1.1.2.1, hasNeg z.1.1.1 z.1.1.2.2.1), mkReps z)) :=
        ((fst.comp hinp).pair ((fst.comp (snd.comp hinp)).pair
          (hasNegC.comp (fst.comp hinp) (fst.comp (snd.comp (snd.comp hinp)))))).pair cmkReps
      exact Partrec.bind (hpf.comp harg) hstep3.to₂
    have hstep1 : Partrec (fun z : Inp × (ℕ × ℕ) =>
        (rootTable (z.1.1, UnitAnn.cap (2 * heightBound z.1.1.length
          (UnitClassRegulatorMajorantAux.majorant z.1.1) z.2.1 z.2.2))).bind fun tbl =>
          (partFilterL (fun u : (A × B × Bool) × B => u.2)
            (fun w => testGen (w.1.1, w.2))
            ((z.1.1, z.1.2.1, hasNeg z.1.1 z.1.2.2.1), mkReps (z, tbl))).bind fun gens =>
            (findD (z.1.1, z.1.2.2.1, mkReps (z, tbl))).bind fun D =>
              (partMapL (fun u : (A × B × ℕ × Bool) × B => u.2)
                (fun w => mkGenRec (w.1.1, w.2))
                ((z.1.1, z.1.2.1, D, hasNeg z.1.1 z.1.2.2.1), gens)).bind fun grecs =>
                (partFilterL (fun u : (A × B × List P) × List (A × Option A) => u.2)
                  (fun w => testInY (w.1.1, w.2))
                  ((z.1.1, z.1.2.1, z.1.2.2.1),
                    expandAll (mkReps (z, tbl)) grecs)).map finishHits) :=
      Partrec.bind (crootTable.comp ((fst.comp fst).pair hBnat)) hstep2.to₂
    exact Partrec.bind hclearP hstep1.to₂
  -- Now prove correctness of `run`!
  refine ⟨run, crun, ?_⟩
  intro K _ _ a l hv s F b σ hσ2 hb hbranch
  set twoS := hasNeg l F
  set useNorm := b.isSome
  have hmode : useNorm = true ∨ twoS = true := by
    rcases hbranch with ⟨_, hN⟩ | ⟨hbS, _, _⟩
    · exact Or.inr hN
    · exact Or.inl hbS
  have hnormOK_iff : ∀ x : A, normOK l b x = true ↔ (useNorm = true → val a x * σ (val a x) = 1) := by
    intro x
    cases hb_eq : b with
    | none => simp [normOK, useNorm, hb_eq]
    | some t =>
      have ht := hb t (by simp [hb_eq])
      simp only [normOK, useNorm, hb_eq, Option.isSome_some, forall_const, eqA_iff a hv.1,
        val_mulA, val_sigmaEval a σ ht.1 x, show val a [1] = 1 by simp [val, pol]]
  -- Step 1: `clearAll`
  obtain ⟨⟨d_s, d_F⟩, hd_mem, hclear⟩ := hclearAll K a l hv s F
  -- Step 2: `rootTable`
  set Bnat := heightBound l.length (UnitClassRegulatorMajorantAux.majorant l) d_s d_F
  obtain ⟨tbl, htbl_mem, _, htbl_iff⟩ := hrootTable K a l hv (UnitAnn.cap (2 * Bnat))
  have hβ_pos : 0 < d_s * d_F := Nat.mul_pos hclear.1 hclear.2.1
  have hβ_ne : val a (numA (d_s * d_F)) ≠ 0 := by rw [val_numA]; exact Nat.cast_ne_zero.mpr hβ_pos.ne'
  have hβ_int : IsIntegral ℤ (val a (numA (d_s * d_F))) := by rw [val_numA]; exact isIntegral_natCast _
  have hfin_le_B : Module.finrank ℚ K ≤ Bnat := by
    have h1 := (exists_bounded_unit_family (K := K) hv).2.1
    dsimp only [Bnat, heightBound]
    omega
  set reps := mkReps (((l, s, F, b), (d_s, d_F)), tbl)
  have hunitMem' : ∀ x : A, unitMem (l, numA (d_s * d_F), x) = true ↔
      (val a x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ (val a (numA (d_s * d_F)) ^ n * val a x)) ∧
        (∃ n : ℕ, IsIntegral ℤ (val a (numA (d_s * d_F)) ^ n * (val a x)⁻¹))) :=
    hunitMem K a l (numA (d_s * d_F)) hv hβ_ne hβ_int
  have hinvA' : ∀ u : A, val a u ≠ 0 → val a (invA (l, u)) = (val a u)⁻¹ :=
    fun u hu => eq_inv_of_mul_eq_one_right (hinvA K a l hv u hu).1
  have hreps_mem : ∀ x ∈ reps,
      val a x ≠ 0 ∧ (useNorm = true → val a x * σ (val a x) = 1) ∧
      ∀ v : NumberField.FinitePlace K, v ((d_s * d_F : ℕ) : K) = 1 → v (val a x) = 1 := by
    intro x hx
    simp only [reps, mkReps, List.mem_filter, Bool.and_eq_true, hnormOK_iff] at hx
    have hu := (hunitMem' x).mp hx.2.1
    rw [val_numA] at hu
    have hw := (Conjectures.CenterManuscripts.UnitPlaceCriterion K (d_s * d_F) hβ_pos (val a x)).mp hu
    exact ⟨hw.1, hx.2.2, hw.2⟩
  have hreps_cover : ∀ z : K, z ≠ 0 → (useNorm = true → z * σ z = 1) →
      (∀ v : NumberField.FinitePlace K, v ((d_s * d_F : ℕ) : K) = 1 → v z = 1) →
      Height.logHeight₁ z ≤ (Bnat : ℝ) → ∃ y ∈ reps, val a y = z := by
    intro z hz0 hzn hzU hzH
    have hrt := roots_of_logHeight₁_le hfin_le_B hzH
    have hmem_tbl : z ∈ tbl.map (val a) := (htbl_iff z).mpr hrt
    rw [List.mem_map] at hmem_tbl
    obtain ⟨y, hy_tbl, hyz⟩ := hmem_tbl
    refine ⟨y, ?_, hyz⟩
    simp only [reps, mkReps, List.mem_filter, Bool.and_eq_true, hnormOK_iff]
    refine ⟨hy_tbl, ?_, by rwa [hyz]⟩
    rw [hunitMem' y, val_numA, hyz]
    exact (Conjectures.CenterManuscripts.UnitPlaceCriterion K (d_s * d_F) hβ_pos z).mpr ⟨hz0, hzU⟩
  -- Step 3: `gens`
  obtain ⟨gens, hgens_mem, hgens_iff⟩ := partFilterL_ok
    (fun z : (A × B × Bool) × B => z.2) (fun w => testGen (w.1.1, w.2))
    ((l, s, twoS), reps) (fun g => val a g ∈ Osub a s ∧ (twoS = true → (val a g)⁻¹ ∈ Osub a s))
    (fun g hg => by
      have hg0 : val a g ≠ 0 := (hreps_mem g hg).1
      cases hTS : twoS with
      | false =>
        obtain ⟨b1, hb1, hiff1⟩ := hcheckO K a l hv s g
        exact ⟨b1, by simpa [testGen, hTS] using hb1, by simp [hiff1]⟩
      | true =>
        have h1 : reflectsP ((fun w : (A × B × Bool) × A => checkO (w.1.1, w.1.2.1, w.2)) ((l, s, true), g))
            (val a g ∈ Osub a s) := hcheckO K a l hv s g
        have h2 : reflectsP ((fun w : (A × B × Bool) × A => checkO (w.1.1, w.1.2.1, invA (w.1.1, w.2))) ((l, s, true), g))
            ((val a g)⁻¹ ∈ Osub a s) := by
          obtain ⟨b2, hb2, hiff2⟩ := hcheckO K a l hv s (invA (l, g))
          rw [hinvA' g hg0] at hiff2
          exact ⟨b2, hb2, hiff2⟩
        have hb := both_ok (f := fun w : (A × B × Bool) × A => checkO (w.1.1, w.1.2.1, w.2)) (g := fun w : (A × B × Bool) × A => checkO (w.1.1, w.1.2.1, invA (w.1.1, w.2))) h1 h2
        simpa [testGen, hTS] using hb)
  have hgens_in_M : ∀ g ∈ gens, val a g ∈ targetMonoid a s σ useNorm twoS := by
    intro g hg
    obtain ⟨hrep, hO, hiO⟩ := (hgens_iff g).mp hg
    exact ⟨(hreps_mem g hrep).1, (hreps_mem g hrep).2.1, hO, hiO⟩
  have hgens_cover : ∀ z : K, z ∈ targetMonoid a s σ useNorm twoS →
      Height.logHeight₁ z ≤ (Bnat : ℝ) → z ∈ val a '' (gens.toFinset : Set A) := by
    intro z hzM hzH
    -- Every `z ∈ targetMonoid` has `v (d_s * d_F) = 1 → v z = 1`!
    have hzU : ∀ v : NumberField.FinitePlace K, v ((d_s * d_F : ℕ) : K) = 1 → v z = 1 := by
      intro v hv1
      have hv_ds : v (d_s : K) = 1 := by
        have h1 : v (d_s : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (isIntegral_natCast d_s) v
        have h2 : v (d_F : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (isIntegral_natCast d_F) v
        have hp : v (d_s : K) * v (d_F : K) = 1 := by simpa [Nat.cast_mul, map_mul] using hv1
        nlinarith [(NumberField.FinitePlace.pos_iff (w := v)).mpr (Nat.cast_ne_zero.mpr hclear.1.ne' : (d_s : K) ≠ 0),
          (NumberField.FinitePlace.pos_iff (w := v)).mpr (Nat.cast_ne_zero.mpr hclear.2.1.ne' : (d_F : K) ≠ 0)]
      have hvs : ∀ u ∈ s, v (val a u) ≤ 1 := fun u hu => by
        have h := (ClearByPowers.integral_iff _).mp (hclear.2.2.2.1 u hu) v
        simpa [map_mul, hv_ds] using h
      have hle : v z ≤ 1 := val_le_one_of_mem_Osub hzM.2.2.1 v hvs
      have hge : 1 ≤ v z := by
        rcases hmode with hUN | hTS
        · have hσvs : ∀ u ∈ s, sigmaFinitePlace σ v (val a u) ≤ 1 := fun u hu => by
            have h := (ClearByPowers.integral_iff _).mp (hclear.2.2.2.1 u hu) (sigmaFinitePlace σ v)
            have hσds : sigmaFinitePlace σ v (d_s : K) = 1 := by
              rw [sigmaFinitePlace_apply, show σ (d_s : K) = (d_s : K) from map_natCast σ d_s, hv_ds]
            simpa [map_mul, hσds] using h
          have hleσ : v (σ z) ≤ 1 := by
            rw [← sigmaFinitePlace_apply]; exact val_le_one_of_mem_Osub hzM.2.2.1 _ hσvs
          have h1 : v z * v (σ z) = 1 := by rw [← map_mul, hzM.2.1 hUN, map_one]
          nlinarith [(NumberField.FinitePlace.pos_iff (w := v)).mpr hzM.1]
        · have hinv : v z⁻¹ ≤ 1 := val_le_one_of_mem_Osub (hzM.2.2.2 hTS) v hvs
          rw [map_inv₀] at hinv
          exact (inv_le_one₀ (NumberField.FinitePlace.pos_iff.mpr hzM.1)).mp hinv
      exact le_antisymm hle hge
    obtain ⟨g, hg_rep, hgz⟩ := hreps_cover z hzM.1 hzM.2.1 hzU hzH
    refine ⟨g, List.mem_toFinset.mpr ((hgens_iff g).mpr ⟨hg_rep, hgz ▸ hzM.2.2.1, fun h => hgz ▸ hzM.2.2.2 h⟩), hgz⟩
  -- Step 4: `findD`
  have hexD : ∃ D : ℕ, testD (l, F, reps) D = true := by
    let vals : List K := reps.flatMap fun y => F.flatMap fun p =>
      (groupLaurent l p).map fun t => val a t.2 * (val a y) ^ t.1
    obtain ⟨D, hDpos, hDint⟩ := AffineParameter.allInt vals.toFinset
    refine ⟨D, ?_⟩
    simp only [testD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hDpos, fun y hy p hp t ht => ?_⟩
    have hint' : ∀ u : A, intTest (l, u) = true ↔ IsIntegral ℤ (val a u) := fun u => hintTest K a l hv u
    rw [hint', val_mulA, val_mulA, val_numA, val_zpowA hv y (hreps_mem y hy).1 t.1]
    apply hDint (val a t.2 * (val a y) ^ t.1)
    rw [List.mem_toFinset, List.mem_flatMap]
    exact ⟨y, hy, List.mem_flatMap.mpr ⟨p, hp, List.mem_map_of_mem ht⟩⟩
  obtain ⟨D, hD_mem, hD_ok⟩ := hfindD (l, F, reps) hexD
  simp only [testD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hD_ok
  have hD_pos : 0 < D := hD_ok.1
  have hD_clear : ∀ y ∈ reps, ∀ p ∈ F, ∀ t ∈ groupLaurent l p,
      IsIntegral ℤ ((D : K) * val a t.2 * (val a y) ^ t.1) := by
    intro y hy p hp t ht
    have h := hD_ok.2 y hy p hp t ht
    have hint' : ∀ u : A, intTest (l, u) = true ↔ IsIntegral ℤ (val a u) := fun u => hintTest K a l hv u
    rw [hint', val_mulA, val_mulA, val_numA, val_zpowA hv y (hreps_mem y hy).1 t.1,
      ← mul_assoc] at h
    exact h
  -- Step 5: `grecs` via `partMapL`
  obtain ⟨grecs, hgrecs_mem, hgrecs_rel⟩ := partMapL_ok
    (fun z : (A × B × ℕ × Bool) × B => z.2) (fun w => mkGenRec (w.1.1, w.2))
    ((l, s, D, twoS), gens) (GenRecOK a l s σ D useNorm twoS)
    (fun g hg => by
      have hgM := hgens_in_M g hg
      cases hnt : isNotRootOfUnity l g with
      | false =>
        have hord := rootOrder_spec hv hgM.1 hnt
        refine ⟨(g, false, 0, 1, rootOrder l g), ?_, ?_⟩
        · simp [mkGenRec, hnt]
        · refine ⟨rfl, hnt.symm, hgM, le_rfl, hord.1, fun _ => hord.2, fun h => by simp at h⟩
      | true =>
        have hrefl : ∀ n : ℕ, reflectsP (testPer (((l, s, D, twoS), g), n))
            (let ap := if twoS then 0 else n.unpair.1
             let e := (if twoS then n else n.unpair.2) + 1
             ((val a g) ^ (ap + e) - (val a g) ^ ap) * (D : K)⁻¹ ∈ Osub a s) := by
          intro n
          obtain ⟨bo, hbo, hiff⟩ := hcheckO K a l hv s
            (mulA (subA (powA g ((if twoS then 0 else n.unpair.1) +
                ((if twoS then n else n.unpair.2) + 1)))
              (powA g (if twoS then 0 else n.unpair.1))) (invNatQ D))
          refine ⟨bo, hbo, hiff.trans ?_⟩
          rw [val_mulA, val_subA, val_powA, val_powA, val_invNatQ a hD_pos]
        have hex : ∃ n : ℕ,
            let ap := if twoS then 0 else n.unpair.1
            let e := (if twoS then n else n.unpair.2) + 1
            ((val a g) ^ (ap + e) - (val a g) ^ ap) * (D : K)⁻¹ ∈ Osub a s := by
          cases hTS : twoS with
          | true =>
            obtain ⟨e, he, hper⟩ := exists_pure_period hD_pos hgM.2.2.1 (hgM.2.2.2 hTS) hgM.1
            refine ⟨e - 1, ?_⟩
            simpa [Nat.sub_add_cancel he] using hper
          | false =>
            obtain ⟨ap, e, he, hper⟩ := exists_preperiod_period hD_pos hgM.2.2.1
            refine ⟨Nat.pair ap (e - 1), ?_⟩
            simpa [Nat.unpair_pair, Nat.sub_add_cancel he] using hper
        obtain ⟨n, hn_mem, hn_ok⟩ := hfindPer ((l, s, D, twoS), g) _ hrefl hex
        refine ⟨(g, true, if twoS then 0 else n.unpair.1,
            (if twoS then n else n.unpair.2) + 1,
            (if twoS then 0 else n.unpair.1) + ((if twoS then n else n.unpair.2) + 1)), ?_, ?_⟩
        · simp only [mkGenRec, hnt, ↓reduceIte]
          exact Part.mem_map _ hn_mem
        · refine ⟨rfl, hnt.symm, hgM, Nat.succ_pos _, Nat.le_add_left 1 _, fun h => by simp at h, fun _ =>
            ⟨rfl, fun hTS => by simp [hTS], hn_ok⟩⟩)
  have hgrecs_ok : ∀ gr ∈ grecs, GenRecOK a l s σ D useNorm twoS gr.1 gr := by
    intro gr hgr
    have ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hgrecs_rel
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgr
    have hR := hget i (hlen ▸ hi) hi
    simp only [List.get_eq_getElem] at hR
    rwa [hR.1]
  have hgrecs_fst : grecs.map Prod.fst = gens := by
    have ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hgrecs_rel
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp only [List.getElem_map]
    exact (hget i hi2 (by simpa using hi1)).1
  -- Step 6: `cands` and `hits`
  set cands := expandAll reps grecs
  have hcands_sound := expandAll_sound hv reps grecs hgrecs_ok
  obtain ⟨hits, hhits_mem, hhits_iff⟩ := partFilterL_ok
    (fun z : (A × B × List P) × List (A × Option A) => z.2) (fun w => testInY (w.1.1, w.2))
    ((l, s, F), cands) (fun p => ∀ q ∈ F, evL a (val a p.1, (val a p.1)⁻¹) q ∈ Osub a s)
    (fun p hp => by
      have hp0 : val a p.1 ≠ 0 := by
        obtain ⟨y, hy, m, hm, hpm⟩ := (hcands_sound p hp).1
        rw [hpm]; exact mul_ne_zero (hreps_mem y hy).1 hm.1
      apply all_ok
      intro q hq
      obtain ⟨bo, hbo, hiff⟩ := hcheckO K a l hv s (evalLaurentA invA l q p.1)
      refine ⟨bo, hbo, hiff.trans ?_⟩
      change val a (evalPolyA q p.1 (invA (l, p.1))) ∈ Osub a s ↔ _
      rw [val_evalPolyA, hinvA' p.1 hp0]
      rfl)
  -- Membership of `finishHits hits` in `run (l, s, F, b)`
  have hres_mem : finishHits hits ∈ run (l, s, F, b) := by
    dsimp only [run]
    refine Part.mem_bind_iff.mpr ⟨(d_s, d_F), hd_mem, ?_⟩
    refine Part.mem_bind_iff.mpr ⟨tbl, htbl_mem, ?_⟩
    refine Part.mem_bind_iff.mpr ⟨gens, hgens_mem, ?_⟩
    refine Part.mem_bind_iff.mpr ⟨D, hD_mem, ?_⟩
    refine Part.mem_bind_iff.mpr ⟨grecs, hgrecs_mem, ?_⟩
    exact Part.mem_map _ hhits_mem
  refine ⟨finishHits hits, hres_mem, ?_⟩
  have hneg_cond : twoS = false → ∀ p ∈ F, ∀ t ∈ groupLaurent l p, 0 ≤ t.1 := by
    intro hTS p hp t ht
    by_contra hlt
    push_neg at hlt
    have htrue : hasNeg l F = true := by
      simp only [hasNeg, List.any_eq_true, hasNegP, decide_eq_true_eq]
      exact ⟨p, hp, t, ht, hlt⟩
    change hasNeg l F = false at hTS
    rw [htrue] at hTS; exact Bool.noConfusion hTS
  have hhit_in_Y : ∀ p ∈ hits,
      val a p.1 ≠ 0 ∧ (useNorm = true → val a p.1 * σ (val a p.1) = 1) ∧
      ∀ q ∈ F, evL a (val a p.1, (val a p.1)⁻¹) q ∈ Osub a s := by
    intro p hp
    obtain ⟨hpc, hpF⟩ := (hhits_iff p).mp hp
    obtain ⟨y, hy, m, hm, hpm⟩ := (hcands_sound p hpc).1
    refine ⟨by rw [hpm]; exact mul_ne_zero (hreps_mem y hy).1 hm.1, fun hUN => ?_, hpF⟩
    rw [hpm, map_mul]
    calc val a y * m * (σ (val a y) * σ m) = (val a y * σ (val a y)) * (m * σ m) := by ring
      _ = 1 * 1 := by rw [(hreps_mem y hy).2.1 hUN, hm.2.1 hUN]
      _ = 1 := one_mul 1
  -- Case split on `hits.find? (fun p => p.2.isSome)`
  dsimp only [finishHits]
  cases hfind : hits.find? (fun p => p.2.isSome) with
  | none =>
    -- Branch 2: NO periodic hit! Return `some (hits.map Prod.fst)`!
    refine ⟨?_, fun h => by simp at h⟩
    intro w hw x
    simp only [Option.mem_def, Option.some.injEq] at hw
    subst hw
    constructor
    · intro hx
      rw [List.mem_map] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      rw [List.mem_map] at hu
      obtain ⟨p, hp, rfl⟩ := hu
      exact hhit_in_Y p hp
    · rintro ⟨hx0, hxn, hxF⟩
      -- By `monoid_and_reps_bound`, `x = y * m` with `y ∈ reps`, `m ∈ closure (gens)`!
      obtain ⟨hgen_M, hcov_Y⟩ := monoid_and_reps_bound hv hclear σ hσ2 useNorm twoS hmode
      have hbr2 : (twoS = true ∧ hasPos l F = true ∧ hasNeg l F = true) ∨
          (twoS = false ∧ useNorm = true ∧ hasPos l F = true) := by
        rcases hbranch with ⟨hP, hN⟩ | ⟨hbS, hP, hN⟩
        · exact Or.inl ⟨hN, hP, hN⟩
        · exact Or.inr ⟨hN, hbS, hP⟩
      obtain ⟨yK, mK, hxy, hmK, hyK0, hyKn, hyKU, hyKH⟩ := hcov_Y hbr2 x hx0 hxn hxF
      obtain ⟨y, hy_rep, hy_eq⟩ := hreps_cover yK hyK0 hyKn hyKU hyKH
      have hm_cl : mK ∈ Submonoid.closure (val a '' (grecs.map Prod.fst).toFinset) := by
        rw [hgrecs_fst]
        have hsub : {g : K | g ∈ targetMonoid a s σ useNorm twoS ∧ Height.logHeight₁ g ≤ (Bnat : ℝ)} ⊆
            val a '' (gens.toFinset : Set A) := fun g hg => hgens_cover g hg.1 hg.2
        exact Submonoid.closure_mono hsub (hgen_M mK hmK)
      obtain ⟨p, hp_cand, m', hm', hpm', hcong, hnone⟩ :=
        expandAll_complete hD_pos reps grecs hgrecs_ok hy_rep hm_cl
      -- Show `p ∈ hits` by congruence invariance!
      have hp_F : ∀ q ∈ F, evL a (val a p.1, (val a p.1)⁻¹) q ∈ Osub a s := by
        intro q hq
        rw [hpm']
        refine (evL_congruence_iff hv.1 hD_pos (hreps_mem y hy_rep).1 hmK.1 hm'.1 twoS
          (fun h => hneg_cond h q hq) (hD_clear y hy_rep q hq)
          hmK.2.2.1 hm'.2.2.1 hmK.2.2.2 hm'.2.2.2 hcong).mp ?_
        rw [hy_eq, ← hxy]; exact hxF q hq
      have hp_hit : p ∈ hits := (hhits_iff p).mpr ⟨hp_cand, hp_F⟩
      have hp2_none : p.2 = none := by
        by_contra hne
        have his : p.2.isSome = true := Option.isSome_iff_ne_none.mpr hne
        have := List.find?_eq_none.mp hfind p hp_hit
        exact this his
      have hm'_eq : m' = mK := hnone hp2_none
      rw [List.mem_map]
      refine ⟨p.1, List.mem_map_of_mem hp_hit, ?_⟩
      rw [hpm', hy_eq, hm'_eq, ← hxy]
  | some p =>
    have hp_hit : p ∈ hits := List.mem_of_find?_eq_some hfind
    have hp_isSome : p.2.isSome = true := List.find?_some (p := fun p : A × Option A => p.2.isSome) hfind
    rcases p with ⟨px, po⟩
    cases po with
    | none => simp at hp_isSome
    | some c =>
      have hp2 : (px, some c).2 = some c := rfl
      -- Branch 1: periodic hit `(px, some c)`! Return `(none, px, c)`!
      refine ⟨fun w hw => by simp at hw, fun _ => ?_⟩
      obtain ⟨hpc, hpF⟩ := (hhits_iff (px, some c)).mp hp_hit
      obtain ⟨y, hy_rep, m', hm', gr, hgr_mem, hnt_t, k, hk_ge, hp_val, hc_val⟩ :=
        (hcands_sound (px, some c) hpc).2 c hp2
      have hgr := hgrecs_ok gr hgr_mem
      obtain ⟨_, hap_two, hper⟩ := hgr.2.2.2.2.2.2 hnt_t
      have hY_p := hhit_in_Y (px, some c) hp_hit
      have hnot_rot : val a gr.1 ≠ 0 ∧ ∀ m : ℕ, 1 ≤ m → (val a gr.1) ^ m ≠ 1 :=
        (isNotRootOfUnity_iff hv gr.1).mp (hgr.2.1.symm.trans hnt_t)
      have hc_not_rot : val a c ≠ 0 ∧ ∀ m : ℕ, 1 ≤ m → (val a c) ^ m ≠ 1 := by
        rw [hc_val]
        refine ⟨pow_ne_zero _ hnot_rot.1, fun m hm hpow => ?_⟩
        rw [← pow_mul] at hpow
        exact hnot_rot.2 (gr.2.2.2.1 * m) (Nat.mul_pos hgr.2.2.2.1 hm) hpow
      have hc_norm : useNorm = true → val a c * σ (val a c) = 1 := fun hUN => by
        rw [hc_val, map_pow, ← mul_pow, hgr.2.2.1.2.1 hUN, one_pow]
      refine ⟨hY_p, injective_orbit_of_not_root hY_p.1 hc_not_rot.1 hc_not_rot.2, fun n => ?_, fun q hq => ?_⟩
      · refine ⟨mul_ne_zero hY_p.1 (pow_ne_zero n hc_not_rot.1), fun hUN => ?_⟩
        rw [map_mul, map_pow]
        calc val a px * (val a c) ^ n * (σ (val a px) * (σ (val a c)) ^ n)
          _ = (val a px * σ (val a px)) * (val a c * σ (val a c)) ^ n := by rw [mul_pow]; ring
          _ = 1 * 1 ^ n := by rw [hY_p.2.1 hUN, hc_norm hUN]
          _ = 1 := by simp
      · have horb := orbit_witness_of_periodic hv.1 hD_pos twoS (fun h => hneg_cond h q hq)
          (hreps_mem y hy_rep).1 hm'.1 hgr.2.2.1.1 (hD_clear y hy_rep q hq)
          hm'.2.2.1 hm'.2.2.2 hgr.2.2.1.2.2.1 hgr.2.2.1.2.2.2 hk_ge hap_two hper
        simpa only [← hp_val, ← hc_val] using horb

end LaurentOrbit
