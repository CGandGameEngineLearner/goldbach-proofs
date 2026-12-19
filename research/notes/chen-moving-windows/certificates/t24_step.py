"""Integer certificates at eta=0.90 for the same original 24-box assumption."""
import critical_dispersion_certificate as cert
from ml_pointwise_mean import cell_curves


def rules_of(data):
    return [(tuple(p), j, w) for p, j, w in data["weights"]]


def switch_units(table, grid, excluded, orders=None):
    cert.SCALE = 10**9
    cost, _ = cert.certify(grid, 9000, 4500, 1000, table["edges"], rules_of(table),
                           (1, 1), part="switch", excluded=excluded,
                           switch_orders=orders, mean_curves=cell_curves)
    return -cost
