import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace EsythiumGridEnergy

open scoped Classical

private def B (w : List ℕ) : ℕ :=
  (w.foldr (fun e (z : ℕ × ℕ) => (3*z.1,z.1+2^e*z.2)) (1,0)).2
private abbrev valid (y : ℕ) (w : List ℕ) : Prop :=
  (∀ e∈w,0<e) ∧ (2^w.sum*y) % (3^w.length)=B w % (3^w.length)
private abbrev hit (u v : List ℕ) : Prop :=
  let m := 3^(min u.length v.length)
  (2^v.sum*B u) % m = (2^u.sum*B v) % m
private theorem co32 (k S : ℕ) : Nat.Coprime (3^k) (2^S) :=
  ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _

private theorem residue (S k b : ℕ) :
    ∃ r : ℕ, r<3^k ∧ ∀ i : ℕ, 2^S*(2*i+1) ≡ b [MOD 3^k] ↔ i % (3^k)=r := by
  let M := 3^k
  have hM : 0<M := by dsimp [M]; positivity
  let f (i : ℕ) := 2^S*(2*i+1)
  have hc : ∀ i j, f i ≡ f j [MOD M] → i ≡ j [MOD M] := by
    intro i j h
    have h' : 2*i+1 ≡ 2*j+1 [MOD M] := Nat.ModEq.cancel_left_of_coprime (co32 k S) h
    have h'' : 2*i ≡ 2*j [MOD M] := Nat.ModEq.add_right_cancel' 1 h'
    exact Nat.ModEq.cancel_left_of_coprime (by simpa using co32 k 1) h''
  let F : Fin M → Fin M := fun i => ⟨f i % M,Nat.mod_lt _ hM⟩
  have hinj : Function.Injective F := by
    intro x y h
    have hh := congrArg Fin.val h
    have hmod := hc x y hh
    apply Fin.ext
    simpa [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using hmod
  obtain ⟨r,hr⟩ := (Finite.surjective_of_injective hinj) (⟨b % M,Nat.mod_lt _ hM⟩ : Fin M)
  have hroot : f r ≡ b [MOD M] := congrArg Fin.val hr
  refine ⟨r,r.isLt,?_⟩
  intro i
  constructor
  · intro hi
    have hm := hc i r (hi.trans hroot.symm)
    simpa [Nat.ModEq,Nat.mod_eq_of_lt r.isLt] using hm
  · intro hi
    have hmod : i ≡ (r:ℕ) [MOD M] := by
      change i % M = (r:ℕ) % M
      rwa [Nat.mod_eq_of_lt r.isLt]
    exact (((hmod.mul_left 2).add_right 1).mul_left _).trans hroot

private theorem block_sum (M Q r : ℕ) (hr : r<M) (a : ℝ) :
    (∑ i ∈ Finset.range (Q*M), if i % M=r then a else 0) = (Q:ℝ)*a := by
  induction Q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih]
    have hb : (∑ i ∈ Finset.range M, if (q*M+i) % M=r then a else 0) = a := by
      calc _ = ∑ i ∈ Finset.range M, if i=r then a else 0 := by
             apply Finset.sum_congr rfl
             intro i hi
             simp [Nat.add_mod,Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
           _ = a := by simp [hr]
    rw [hb]
    push_cast
    ring

private theorem single (D : ℕ) (w : List ℕ) (hk : w.length≤D) (hp : ∀ e∈w,0<e) (a : ℝ) :
    (∑ i ∈ Finset.range (3^D), if valid (2*i+1) w then a else 0) =
       (3:ℝ)^(D-w.length)*a := by
  classical
  obtain ⟨r,hr,hs⟩ := residue w.sum w.length (B w)
  have hval (i : ℕ) : valid (2*i+1) w ↔ i % (3^w.length)=r := by
    exact ⟨fun h => (hs i).mp h.2,fun h => ⟨hp,(hs i).mpr h⟩⟩
  calc _ = ∑ i ∈ Finset.range (3^D), if i % (3^w.length)=r then a else 0 := by
         apply Finset.sum_congr rfl
         intro i hi
         simp only [hval]
       _ = (3:ℝ)^(D-w.length)*a := by
         rw [show (3:ℕ)^D = 3^(D-w.length)*3^w.length by rw [←pow_add,show D-w.length+w.length=D by omega]]
         simpa using block_sum (3^w.length) (3^(D-w.length)) r hr a

private theorem hit_symm (u v : List ℕ) : hit u v ↔ hit v u := by
  simp only [hit,min_comm u.length v.length]
  exact eq_comm

private theorem compatibility (u v : List ℕ) (h : u.length≤v.length)
    (hp : ∀ e∈u, 0<e) (y : ℕ) (hv : valid y v) : valid y u ↔ hit u v := by
  let M := 3^u.length
  have dvd : M ∣ 3^v.length := by
    exact pow_dvd_pow 3 h
  have hdee : 2^v.sum*y ≡ B v [MOD M] := Nat.ModEq.of_dvd dvd hv.2
  have hbase : 2^v.sum*(2^u.sum*y) ≡ 2^u.sum*B v [MOD M] := by
    simpa only [Nat.mul_left_comm] using hdee.mul_left (2^u.sum)
  change (_ ∧ 2^u.sum*y ≡ B u [MOD M]) ↔ _
  unfold hit
  rw [min_eq_left h]
  constructor
  · intro hh
    exact ((hh.2.mul_left _).symm).trans hbase
  · intro hh
    exact ⟨hp, Nat.ModEq.cancel_left_of_coprime (co32 u.length v.sum) (hbase.trans hh.symm)⟩

private noncomputable def coeff (p : List ℕ → ℝ) (w : List ℕ) (i : ℕ) : ℝ := by
  classical
  exact if valid (2*i+1) w then (3:ℝ)^w.length*p w else 0

private theorem single_coeff (D : ℕ) (u : List ℕ) (hk : u.length≤D) (hp : ∀ e∈u,0<e)
    (p : List ℕ → ℝ) :
    (∑ i ∈ Finset.range (3^D), coeff p u i) = (3:ℝ)^D*p u := by
  classical
  unfold coeff
  rw [single D u hk hp,←mul_assoc,←pow_add,show D-u.length+u.length=D by omega]

private theorem ordered_pair (D : ℕ) (u v : List ℕ) (h : u.length≤v.length)
    (hvD : v.length≤D) (hu : ∀ e∈u,0<e) (hv : ∀ e∈v,0<e) (p : List ℕ→ℝ) :
    (∑ i ∈ Finset.range (3^D), coeff p u i*coeff p v i) =
      (3:ℝ)^D*(if hit u v then (3:ℝ)^(min u.length v.length)*p u*p v else 0) := by
  classical
  by_cases hh : hit u v
  · simp only [ite_eq_left hh,min_eq_left h]
    calc _ = ∑ i ∈ Finset.range (3^D), if valid (2*i+1) v then
                 ((3:ℝ)^u.length*p u)*((3:ℝ)^v.length*p v) else 0 := by
           apply Finset.sum_congr rfl
           intro i hi
           by_cases hv' : valid (2*i+1) v
           · simp only [coeff,ite_eq_left hv',ite_eq_left ((compatibility u v h hu _ hv').mpr hh)]
           · simp [coeff,hv']
         _ = (3:ℝ)^(D-v.length)*(((3:ℝ)^u.length*p u)*((3:ℝ)^v.length*p v)) := single D v hvD hv _
         _ = _ := by
           have hm : (3:ℝ)^(D-v.length)*3^v.length=3^D := by
             rw [←pow_add,show D-v.length+v.length=D by omega]
           rw [←hm]
           ring
  · simp only [ite_eq_right hh,mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hv' : valid (2*i+1) v
    · have hu' : ¬valid (2*i+1) u := fun h' => hh ((compatibility u v h hu _ hv').mp h')
      simp [coeff,hu']
    · simp [coeff,hv']

private theorem pair (D : ℕ) (u v : List ℕ) (hD : u.length≤D) (hD' : v.length≤D)
    (hu : ∀ e∈u,0<e) (hv : ∀ e∈v,0<e) (p : List ℕ→ℝ) :
    (∑ i ∈ Finset.range (3^D), coeff p u i*coeff p v i) =
      (3:ℝ)^D*(if hit u v then (3:ℝ)^(min u.length v.length)*p u*p v else 0) := by
  classical
  rcases le_total u.length v.length with h|h
  · exact ordered_pair D u v h hD' hu hv p
  · calc _ = ∑ i ∈ Finset.range (3^D), coeff p v i*coeff p u i := by
           apply Finset.sum_congr rfl
           intro i hi
           ring
         _ = _ := ordered_pair D v u h hD hv hu p
         _ = _ := by
           by_cases hh : hit u v
           · simp only [ite_eq_left hh,ite_eq_left ((hit_symm u v).mp hh),min_comm v.length u.length]
             ring
           · have hh' : ¬hit v u := fun h' => hh ((hit_symm u v).mpr h')
             simp only [ite_eq_right hh,ite_eq_right hh']

theorem gridWordEnergyFrozen :
    by
      classical
      exact (let B : List ℕ → ℕ := fun w => (w.foldr (fun e (z : ℕ × ℕ) => (3 * z.1, z.1 + 2 ^ e * z.2)) (1, 0)).2; let Valid : ℕ → List ℕ → Prop := fun y w => (∀ e ∈ w, 0 < e) ∧ (2 ^ w.sum * y) % (3 ^ w.length) = B w % (3 ^ w.length); let Hit : List ℕ → List ℕ → Prop := fun u v => let m := 3 ^ (min u.length v.length); (2 ^ v.sum * B u) % m = (2 ^ u.sum * B v) % m; ∀ D : ℕ, ∀ W : Finset (List ℕ), (∀ w ∈ W, w.length ≤ D ∧ ∀ e ∈ w, 0 < e) → ∀ p : List ℕ → ℝ, let A : ℕ → ℝ := fun i => ∑ w ∈ W, if Valid (2 * i + 1) w then (3 : ℝ) ^ w.length * p w else 0; (∑ i ∈ Finset.range (3 ^ D), A i) = (3 : ℝ) ^ D * (∑ w ∈ W, p w) ∧ (∑ i ∈ Finset.range (3 ^ D), (A i) ^ 2) = (3 : ℝ) ^ D * (∑ u ∈ W, ∑ v ∈ W, if Hit u v then (3 : ℝ) ^ (min u.length v.length) * p u * p v else 0)) := by
  classical
  change ∀ D : ℕ, ∀ W : Finset (List ℕ), (∀ w∈W,w.length≤D ∧ ∀ e∈w,0<e) →
    ∀ p : List ℕ→ℝ,
      (∑ i ∈ Finset.range (3^D),∑ w ∈ W,coeff p w i)=(3:ℝ)^D*(∑ w ∈ W,p w) ∧
      (∑ i ∈ Finset.range (3^D),(∑ w ∈ W,coeff p w i)^2) =
        (3:ℝ)^D*(∑ u ∈ W,∑ v ∈ W,if hit u v then (3:ℝ)^(min u.length v.length)*p u*p v else 0)
  intro D W hw p
  constructor
  · rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w h
    exact single_coeff D w (hw w h).1 (hw w h).2 p
  · calc _ = ∑ i ∈ Finset.range (3^D),∑ u ∈ W,∑ v ∈ W, coeff p u i*coeff p v i := by
           apply Finset.sum_congr rfl
           intro i hi
           rw [pow_two,Finset.sum_mul]
           apply Finset.sum_congr rfl
           intro u hu
           exact Finset.mul_sum .. 
         _ = ∑ u ∈ W,∑ v ∈ W,∑ i ∈ Finset.range (3^D),coeff p u i*coeff p v i := by
           rw [Finset.sum_comm]
           apply Finset.sum_congr rfl
           intro u hu
           rw [Finset.sum_comm]
         _ = _ := by
           rw [Finset.mul_sum]
           apply Finset.sum_congr rfl
           intro u hu
           rw [Finset.mul_sum]
           apply Finset.sum_congr rfl
           intro v hv
           exact pair D u v (hw u hu).1 (hw v hv).1 (hw u hu).2 (hw v hv).2 p

end EsythiumGridEnergy

theorem Conjectures.Collatz.GridWordEnergy : (by
  classical
  exact (let B : List ℕ → ℕ := fun w => (w.foldr (fun e (z : ℕ × ℕ) => (3 * z.1, z.1 + 2 ^ e * z.2)) (1, 0)).2; let Valid : ℕ → List ℕ → Prop := fun y w => (∀ e ∈ w, 0 < e) ∧ (2 ^ w.sum * y) % (3 ^ w.length) = B w % (3 ^ w.length); let Hit : List ℕ → List ℕ → Prop := fun u v => let m := 3 ^ (min u.length v.length); (2 ^ v.sum * B u) % m = (2 ^ u.sum * B v) % m; ∀ D : ℕ, ∀ W : Finset (List ℕ), (∀ w ∈ W, w.length ≤ D ∧ ∀ e ∈ w, 0 < e) → ∀ p : List ℕ → ℝ, let A : ℕ → ℝ := fun i => ∑ w ∈ W, if Valid (2 * i + 1) w then (3 : ℝ) ^ w.length * p w else 0; (∑ i ∈ Finset.range (3 ^ D), A i) = (3 : ℝ) ^ D * (∑ w ∈ W, p w) ∧ (∑ i ∈ Finset.range (3 ^ D), (A i) ^ 2) = (3 : ℝ) ^ D * (∑ u ∈ W, ∑ v ∈ W, if Hit u v then (3 : ℝ) ^ (min u.length v.length) * p u * p v else 0))) := by
  exact EsythiumGridEnergy.gridWordEnergyFrozen
