import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ClosureErAmbientPrismTheory

noncomputable section

namespace InitP269PrismTransfer

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits
open Conjectures.Bsd.ErUpperMegaB

def toWPrism {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    {v : Conjectures.Bsd.ErUpperMegaB.FinEmb K p} {J : ℤ}
    (P : Conjectures.Bsd.ErUpperMegaB.WPrism v J) :
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.WPrism v J where
  R := P.R
  ring := P.ring
  isDomain := P.isDomain
  localRing := P.localRing
  u := P.u
  μ := P.μ
  map := P.map
  e := P.e
  Xi := P.Xi
  β := P.β
  c := P.c
  q_gt := P.q_gt
  p_prime := P.p_prime
  u_prime := P.u_prime
  p_ndvd := P.p_ndvd
  u_ndvd := P.u_ndvd
  maximal := P.maximal
  μ_pos := P.μ_pos
  teich := P.teich
  teich_norm := P.teich_norm
  e_pos := P.e_pos
  e_mul := P.e_mul
  ζ_lifts := P.ζ_lifts
  Xi_eq := P.Xi_eq
  prod_beta := P.prod_beta
  beta_reg := P.beta_reg
  beta_dvd := P.beta_dvd
  U_not := P.U_not
  p_not := P.p_not
  beta_unit := P.beta_unit
  beta_card := P.beta_card
  c_eq := P.c_eq
  c_symm := P.c_symm
  c_self := P.c_self
  c_sum := P.c_sum
  c_sum_ne := P.c_sum_ne
  c_residue := P.c_residue
  c_norm := P.c_norm
  c_frob := P.c_frob
  ram_lb := P.ram_lb

end InitP269PrismTransfer

theorem Conjectures.Bsd.ShaAvInitP269PrismApi :
    (Conjectures.Bsd.ShaAvInitialBaseV1.BlockPrismApi) := by
  change Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PrismAPI
  refine ⟨?_, ?_⟩
  · intro K _ _ _ p v J eps h
    obtain ⟨P, hP⟩ := Conjectures.Bsd.ErUpperMegaB.prismAPI.fine v J eps h
    exact ⟨InitP269PrismTransfer.toWPrism P, hP⟩
  · intro K _ _ p v x hx
    exact Conjectures.Bsd.ErUpperMegaB.prismAPI.local_frac v x hx
