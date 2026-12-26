import Mathlib

theorem Conjectures.PrimeCertificates.OrderCert346623031214461 : orderOf (101559956668416 : ZMod 346623031214461) = 19256835067470 := by
  have hKfac : 19256835067470 = 2 * (3^3 * (5 * (7^4 * (11 * (13^2 * (19 * (29^2))))))) := by norm_num
  apply orderOf_eq_of_pow_and_pow_div_prime
  · decide +kernel
  · intro q hq hqK
    rw [hKfac] at hqK
    rcases hq.dvd_mul.mp hqK with h0 | h0r
    · have hqeq : q = 2 :=
        (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h0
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
          · have hqeq : q = 7 :=
              (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h3)
            subst hqeq
            decide +kernel
          · -- q divides the remaining factors
            rcases hq.dvd_mul.mp h3r with h4 | h4r
            · have hqeq : q = 11 :=
                (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4
              subst hqeq
              decide +kernel
            · -- q divides the remaining factors
              rcases hq.dvd_mul.mp h4r with h5 | h5r
              · have hqeq : q = 13 :=
                  (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h5)
                subst hqeq
                decide +kernel
              · -- q divides the remaining factors
                rcases hq.dvd_mul.mp h5r with h6 | h6r
                · have hqeq : q = 19 :=
                    (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h6
                  subst hqeq
                  decide +kernel
                · -- q divides the remaining factors
                  have hqeq : q = 29 :=
                    (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h6r)
                  subst hqeq
                  decide +kernel
