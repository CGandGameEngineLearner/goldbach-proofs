import Conjectures.Bsd.ClosureUpperAirClutchV1



theorem Conjectures.Bsd.UpperAcAirportLeaseCap : (Conjectures.Bsd.UpperAirClutchV1.StadiumSink.AcAirportLeaseCap) := by
  refine ⟨?_,?_,?_⟩
  · intro r c hc
    have hh : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    exact ⟨hh, by simpa using mul_le_mul_of_nonneg_right hh hc⟩
  · intro K fuel charge overhead hf hu
    refine ⟨|K| + fuel + |charge| + 1000 * overhead + 3200, ?_⟩
    have h := le_abs_self K
    have h' := le_abs_self charge
    have h0 := abs_nonneg K
    have h1 := abs_nonneg charge
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro I E fi fe L r S θ G R χ K K' scores hk _ _ _ _ _ net bank pay
    exact AirLaunch.raised (K := K)
      ⟨net, fun i => (bank i).wins, fun j => (pay j).wins⟩ hk
