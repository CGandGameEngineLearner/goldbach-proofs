import Mathlib

theorem Conjectures.PrimeCertificates.OrderCert681151200677641 : orderOf (125795554554734 : ZMod 681151200677641) = 16217885730420 := by
  have hKfac : 16217885730420 = 2^2 * (3^3 * (5 * (11 * (17 * (19^2 * (23^2 * (29^2))))))) := by norm_num
  apply orderOf_eq_of_pow_and_pow_div_prime
  · decide +kernel
  · intro q hq hqK
    rw [hKfac] at hqK
    rcases hq.dvd_mul.mp hqK with h0 | h0r
    · have hqeq : q = 2 :=
        (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h0)
      subst hqeq
      decide +kernel
    · -- q divides the remaining factors
      rcases hq.dvd_mul.mp h0r with h1 | h1r
      · have hqeq : q = 3 :=
          (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h1)
        subst hqeq
        decide +kernel
      · -- q divides the remaining factors
        rcases hq.dvd_mul.mp h1r with h2 | h2r
        · have hqeq : q = 5 :=
            (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
          subst hqeq
          decide +kernel
        · -- q divides the remaining factors
          rcases hq.dvd_mul.mp h2r with h3 | h3r
          · have hqeq : q = 11 :=
              (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3
            subst hqeq
            decide +kernel
          · -- q divides the remaining factors
            rcases hq.dvd_mul.mp h3r with h4 | h4r
            · have hqeq : q = 17 :=
                (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4
              subst hqeq
              decide +kernel
            · -- q divides the remaining factors
              rcases hq.dvd_mul.mp h4r with h5 | h5r
              · have hqeq : q = 19 :=
                  (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h5)
                subst hqeq
                decide +kernel
              · -- q divides the remaining factors
                rcases hq.dvd_mul.mp h5r with h6 | h6r
                · have hqeq : q = 23 :=
                    (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h6)
                  subst hqeq
                  decide +kernel
                · -- q divides the remaining factors
                  have hqeq : q = 29 :=
                    (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h6r)
                  subst hqeq
                  decide +kernel
