// R[] - non-assignment form
// =========================

bits(32) R[integer n]
    assert n >= 0 &&
           n <= 15;
    return _RName[n];

// R[] - assignment form
// =====================

R[integer n] = bits(32) value
    /* The test machine keeps the
       registers in _RName. */
    _RName[n] = value;
    return;
