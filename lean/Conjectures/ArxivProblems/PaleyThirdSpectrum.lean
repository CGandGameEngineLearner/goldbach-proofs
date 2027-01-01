import Mathlib
import Conjectures.ArxivProblems.PaleyThirdSpectrum.Transfer
import Conjectures.ArxivProblems.PaleyThirdSpectrum.Completions

/-!
# Large maximal cliques in square-order Paley graphs

Our exact refinement of the quarter scale in G. Martin and C. H. Yip,
arXiv:2403.04312v2, Theorem 1.4 and Conjecture 6.4. They study a construction
and a question about limiting sizes. The proposed finite table here is
our own. We reuse our approved PaleyDensitySpectrum, including its field
setup, geometric chart, correlation and confinement results.
-/

noncomputable section

namespace PaleyThird

open Finset PaleyLimit PaleyNeighbors
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
variable {q w : ℕ} {T S V : Finset K} {r x y u v z : K}

def level (T : Finset K) (q w : ℕ) (r : K) :=
  points T w r / 2 + if q % 4 = 3 ∧ r^w = 1 then 4 else 2

variable (D : Plane T q w)
include D

lemma convert_param (hw : w ≠ 0) (hr : valid q r) :
    param q w r = level T q w r := by
  rw [param,level,trace_identity D hw hr.1 hr.2.1 hr.2.2]
  split <;> omega

lemma even_points {p e : ℕ} [Fact p.Prime] [CharP K p]
    (hp : q = p^e) (h : Window 32 q) (hw : w ≠ 0) (hr : valid q r) :
    2 ∣ points T w r := by
  obtain ⟨u,hu⟩ := outside D h
  obtain ⟨v,a,ha,rfl⟩ := exists_pair D hp h hu hr.1 hr.2.1 hr.2.2
  have he := hits_count D a ha
  rw [trace_identity D hw hr.1 hr.2.1 hr.2.2] at he
  omega

lemma canon : T = univ.filter (fun x : K => x^q = x) := by
  ext x
  simp only [mem_filter,mem_univ,true_and,D.fix]

end PaleyThird
end

open PaleyLimit PaleyThird

lemma PaleyThird.prerequisites {k q : ℕ} (h : 1 ≤ k) (hq : sizeCut k ≤ q) :
    Window k q ∧ Sizes.cutoff k (2*k) ≤ q := by
  unfold sizeCut at hq
  exact ⟨⟨h,by omega,by omega⟩,by omega⟩

theorem Conjectures.ArxivProblems.PaleyThirdSpectrum :
  (by
  classical
  exact ∃ Q : ℕ, ∀ q : ℕ, IsPrimePow q → Odd q → Q ≤ q →
    ∀ (E : Type) [Field E] [Fintype E], Fintype.card E = q ^ 2 →
    let T := Finset.univ.filter (fun x : E => x ^ q = x)
    let R := fun r : E => r ∈ T ∧ r ≠ 0 ∧ r ≠ 1
    let w := (q - 1) / 2
    let A := fun r : E => (T.filter fun x => (r*x*(x-1)*(x-r)) ^ w = 1).card
    let L := fun r : E => A r / 2 + if q % 4 = 3 ∧ r ^ w = 1 then 4 else 2
    let C := fun S : Finset E => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSquare (x-y)
    let M := fun S : Finset E => C S ∧ ∀ U, C U → S ⊆ U → U = S
    (∃ r, R r) ∧
    (∀ r, R r → 2 ∣ A r ∧ q ≤ 5 * L r ∧ 3 * L r ≤ q) ∧
    (∀ s, (q ≤ 5 * s ∧ ∃ S, M S ∧ S.card = s) ↔
      s = q ∨ s = (q + q % 4) / 2 ∨ ∃ r, R r ∧ s = L r)) := by
  classical
  refine ⟨sizeCut 32,?_⟩
  intro q hq hodd hlarge E _ _ hE
  obtain ⟨h,hc⟩ := prerequisites (k:=32) (by decide) hlarge
  obtain ⟨p,e,hp,he,hpow⟩ := (isPrimePow_nat_iff _).mp hq
  have hp' : 3 ≤ p := by
    have hp₂ := hp.two_le
    by_contra! hlt
    have hpd : 2 ∣ q := by
      rw [← hpow,show p = 2 by omega]
      exact dvd_pow_self _ he.ne'
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP E p := SquareFields.characteristic (t := e*2) hp
    (by rw [Nat.card_eq_fintype_card,hE,←hpow,pow_mul])
  obtain ⟨w,hw⟩ := hodd
  obtain ⟨σ,hσ⟩ := SquareFields.conjugation hE hq
  obtain ⟨T,hT⟩ := PaleyChart.base_field (RingHom.id E) hE hq.one_lt w hw.symm σ hσ
  have h₂ : (2:E) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff E p 2).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) hp'))
  have D : Plane T q w := ⟨hT,hE,by rw [ringChar.eq E p];omega,h₂⟩
  have hw' : w ≠ 0 := by have := h.base; omega
  have valid_iff (r : E) : r ∈ T ∧ r ≠ 0 ∧ r ≠ 1 ↔ valid q r := by
    rw [D.fix,valid]
  have make (s : ℕ) (hn : q ≤ 5*s) (hs : occurs E s) :
      q ≤ 5*s ∧ ∃ S : Finset E,
        ((∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSquare (x-y)) ∧
          (∀ U : Finset E, (∀ x ∈ U, ∀ y ∈ U, x ≠ y → IsSquare (x-y)) → S ⊆ U → U = S)) ∧
        S.card = s := by
    obtain ⟨S,hS,hc'⟩ := hs
    exact ⟨hn,S,⟨off_diagonal.mp hS.clique,
      fun U hU => hS.maximal U (off_diagonal.mpr hU)⟩,hc'⟩
  dsimp only
  rw [← canon D, show (q-1)/2 = w by omega]
  refine ⟨?_,?_,?_⟩
  · obtain ⟨r,hr⟩ := valid_exists D h
    exact ⟨r,(valid_iff _).mpr hr⟩
  · intro r hr
    have hv := (valid_iff _).mp hr
    have hh := (realized D hpow.symm h hv).2
    rw [convert_param D hw' hv] at hh
    exact ⟨even_points D hpow.symm h hw' hv,hh⟩
  intro s
  constructor
  · rintro ⟨hl,S,hS,rfl⟩
    have hs := full_of_maximal D.negative (off_diagonal.mpr hS.1)
      (fun U hu => hS.2 U (off_diagonal.mp hu))
    rcases possibilities D hp' he hpow.symm h hc hs hl with hq'|hh|⟨r,hr,he'⟩
    · exact Or.inl hq'
    · exact Or.inr (Or.inl hh)
    rw [convert_param D hw' hr] at he'
    exact Or.inr (Or.inr ⟨r,(valid_iff _).mpr hr,he'⟩)
  rintro (hs₀|hh|⟨r,hr,he'⟩)
  · rw [hs₀]
    exact make _ (by omega) (PaleyThird.first D)
  · rw [hh]
    exact make _ (by omega) (PaleyThird.second D hpow.symm h)
  have hv := (valid_iff _).mp hr
  have hval := (convert_param D hw' hv).symm
  have hs : s = param q w r := he'.trans hval
  rw [hs]
  obtain ⟨hs',hn,_⟩ := realized D hpow.symm h hv
  exact make _ hn hs'
