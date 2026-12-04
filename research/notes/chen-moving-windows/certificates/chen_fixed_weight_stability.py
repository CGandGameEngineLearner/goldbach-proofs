"""Transfer the existing 0.91464 certificate to a slightly smaller exponent.

The input lower bound for the direct term and upper bound for the switching
integral are those of ml_pointwise_mean.py and the switching certificate.
Every calculation after those two inputs uses integers or fractions."""



def ceil_div(n, d):
    return -(-n // d)
