import Conjectures.Bsd.ClosureUpperAirClutchV1



theorem Conjectures.Bsd.UpperAcTourDebitPrize : (Conjectures.Bsd.UpperAirClutchV1.TourRace.AcTourDebitPrize) := by
  constructor
  · intro x y s t h h'
    linarith
  · intro I E fi fe L r S θ G R χ K j a echo dot prize h hd he hp
    constructor
    rw [mul_sub]
    linarith only [h,hd,he,hp]
