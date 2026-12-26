import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Compactness
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxUniform

namespace SFD.Tilt
noncomputable section
open Filter SFP SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
variable (R : Tilt)

def generalAt (N : ℕ) (t z : ℤ) :=
  ∀ (e m : ℕ) (w : Word) (p : Pt), 0 < m → e ≤ N → m ≤ N → R.raw t e w p →
    ∃ v q, R.raw z e v q ∧ ∀ j, p j ≡ q j [ZMOD m]
def alternatingAt (r s : Fin 3) (N : ℕ) (t z : ℤ) :=
  ∀ (e m : ℕ) (a u : Word) (n : ℕ) (p : Pt), 0 < m → e ≤ N → m ≤ N →
    a.length + 2 ≤ N → u.length ≤ N → R.raw t e (tailWord a r s n u) p →
    ∃ M q, R.raw z e (tailWord a r s M u) q ∧ ∀ j, p j ≡ q j [ZMOD m]

section
variable (A : Frame) (N : A.I → ℕ) (hN : ∀ i, A.N i = N i)

include hN in
lemma b_nat (x : A.I → ℕ) (hx : ∀ i, x i ≤ N i) : A.B (A.z fun i => (x i:ℤ)) := by
  refine ⟨1,?_⟩
  rw [pow_one]
  apply (Germ.coe_le (f:=fun i => |(x i:ℤ)|) (g:=A.N)).mpr
  exact Eventually.of_forall fun i => by dsimp; rw [abs_of_nonneg (Nat.cast_nonneg _),hN,Nat.cast_le];exact hx i

include hN in
lemma b_len (w : A.I → Word) (hw : ∀ i, (w i).length ≤ N i) : A.boundedWord w := by
  exact ⟨1,Eventually.of_forall fun i => by rw [pow_one,hN,Nat.cast_le];exact hw i⟩

lemma point_eq {t z : A.I → ℤ} (he : A.zz t = A.zz z) : ∃ i, t i = z i :=
  (A.zeq.mp (A.iZ_inj he)).exists

end

lemma worksGeneral (hg : R.GMove) : ∃ k, Works R.generalAt k := by
  apply compactTransfer
  intro A N t z hN ht hc hf
  unfold generalAt at hf
  push Not at hf
  choose e m w p hm he hb hr hn using hf
  have hh : A.zz t ≠ A.zz z := by
    intro hh
    obtain ⟨i,hi⟩ := point_eq A hh
    exact not_forall.mpr (hn i (w i) (p i) (by rw [← hi];exact hr i)) (fun j => Int.ModEq.refl _)
  obtain ⟨i,v,q,hq,hp⟩ := (hg A t z e m hm (b_nat A N hN m hb)
    (b_nat A N hN e he) ht hc hh w p hr).exists
  exact not_forall.mpr (hn i v q hq) hp

lemma worksAlternating (ha : R.AMove) (r s : Fin 3) (hrs : r ≠ s) :
    ∃ k, Works (R.alternatingAt r s) k := by
  apply compactTransfer
  intro A N t z hN ht hc hf
  unfold alternatingAt at hf
  push Not at hf
  choose e m a u n p hm he hb h₁ h₂ hr hn using hf
  have hh : A.zz t ≠ A.zz z := by
    intro hh
    obtain ⟨i,hi⟩ := point_eq A hh
    exact not_forall.mpr (hn i (n i) (p i) (by rw [← hi];exact hr i)) (fun j => Int.ModEq.refl _)
  let v := fun i => a i ++ SurfaceCore.alt r s (n i % 2)
  have hv : A.boundedWord v := by
    apply b_len A N hN
    intro i
    simp only [v,List.length_append,alt_length]
    have := h₁ i
    omega
  have step (i : A.I) (d : ℕ) :
      tailWord (v i) r s (2*d) (u i) = tailWord (a i) r s (n i % 2 + 2*d) (u i) := by
    simp only [tailWord,v,alt_add,List.append_assoc]
  have hin (i : A.I) : R.raw (t i) (e i) (tailWord (v i) r s (2*(n i / 2)) (u i)) (p i) := by
    rw [step,Nat.mod_add_div]
    exact hr i
  obtain ⟨i,M,q,hq,hp⟩ := (ha A t z e m hm (b_nat A N hN m hb) (b_nat A N hN e he)
    ht hc hh v u r s (fun i => n i / 2) p hrs hv (b_len A N hN u h₂) hin).exists
  rw [step] at hq
  exact not_forall.mpr (hn i _ q hq) hp

lemma works (hg : R.GMove) (ha : R.AMove) : ∃ k, Works R.generalAt k ∧
    ∀ r s : Fin 3, r ≠ s → Works (R.alternatingAt r s) k := by
  obtain ⟨k,hk⟩ := R.worksGeneral hg
  have ah (r s : Fin 3) : ∃ j, r ≠ s → Works (R.alternatingAt r s) j := by
    by_cases h : r = s
    · exact ⟨0,fun hn => False.elim (hn h)⟩
    obtain ⟨j,hj⟩ := R.worksAlternating ha r s h
    exact ⟨j,fun _ => hj⟩
  choose f hf using ah
  refine ⟨k + ∑ r, ∑ s, f r s,hk.mono (Nat.le_add_right _ _),?_⟩
  intro r s hrs
  apply (hf r s hrs).mono
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (Finset.single_le_sum (f:=fun r => ∑ s, f r s)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  exact Finset.single_le_sum (f:=f r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

def moveScale (S : Sys) (x : Input) :=
  2 + x.1 + modulus x.2.2 + S.h x.2.1 x.1 x.2.2 + S.B x.2.1 x.1 x.2.2

open Primrec SFB.PR in
lemma pr_moveScale (S : Sys) : Primrec (moveScale S) := by
  have he : Primrec fun a : Input => a.1 := fst
  have hb : Primrec fun a : Input => a.2.1 := fst.comp snd
  have hL : Primrec fun a : Input => a.2.2 := snd.comp snd
  exact add (add (add (add (const 2) he) (mod hL)) (S.pr_h hb he hL)) (S.pr_B hb he hL)

lemma movesOfTransportAux (S : Sys)
    (hl : ∀ b e t : ℕ, (t:ℤ) ≤ S.T b e t) (hg : R.GMove) (ha : R.AMove) :
    Nonempty (R.Moves S) := by
  obtain ⟨k,hg',ha'⟩ := R.works hg ha
  let cut := fun x => moveScale S x ^ k + 1
  let step := fun x => (moveScale S x ^ k).factorial ^ 2
  have hn := SFB.PR.pow (pr_moveScale S) (Primrec.const k)
  have pc : Primrec cut := SFB.PR.add hn (Primrec.const 1)
  have ps : Primrec step := SFB.PR.pow (SFB.PR.fact hn) (Primrec.const 2)
  have hp : ∀ x, 0 < step x := fun _ => pow_pos (Nat.factorial_pos _) _
  refine ⟨⟨cut,step,pc,ps,hp,?_⟩⟩
  intro b e L t z _ ht _ hm
  let N := moveScale S (e,b,L)
  have hN : 2 ≤ N ∧ e ≤ N ∧ modulus L ≤ N ∧ S.h b e L + 2 ≤ N ∧ S.B b e L + 1 ≤ N := by
    simp only [N,moveScale]
    omega
  obtain ⟨h₂,he,hM,h₁,hB⟩ := hN
  have hit : (N:ℤ)^k < S.T b e t := lt_of_lt_of_le
    (by exact_mod_cast (show N^k < t from ht)) (hl b e t)
  have hmod : S.T b e t ≡ S.T b e z [ZMOD ((N^k).factorial:ℤ)^2] := by
    apply S.T_mod
    rw [← Nat.cast_pow]
    exact hm
  constructor
  · intro w p _ _ hr
    exact hg' N h₂ _ _ hit hmod e _ w p (modulus_pos L) he hM hr
  intro a u i j n p hA hU hij _ _ hr
  exact ha' i j hij N h₂ _ _ hit hmod e _ a u n p (modulus_pos L) he hM
    (Nat.le_trans (Nat.add_le_add_right hA _) h₁) (hU.trans hB) hr

lemma movesOfTransport (c r : ℕ) (hg : R.GMove) (ha : R.AMove) :
    Nonempty (R.Moves (R.sys c r)) := by
  apply R.movesOfTransportAux _ _ hg ha
  intro b e t
  have h1 : (1:ℤ) + e + (t:ℤ)^2 ≥ t := by nlinarith [Int.natCast_nonneg e]
  have h2 : (1:ℤ) ≤ 1 + e + (t:ℤ)^2 := by nlinarith [Int.natCast_nonneg e]
  have hc : (1:ℤ) ≤ R.C c r := by have := R.t2;have := R.leC c r;omega
  change (t:ℤ) ≤ Tv (R.C c r) (R.A r) e b t
  unfold Tv
  exact h1.trans ((le_self_pow₀ h2 (by unfold A;omega : (R.A r) ≠ 0)).trans
    ((le_mul_of_one_le_left (by positivity) hc).trans (le_add_of_nonneg_left (by positivity))))


end
end SFD.Tilt
