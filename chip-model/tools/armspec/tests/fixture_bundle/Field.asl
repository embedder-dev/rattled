// Field[] - assignment form
// =========================

Field[bits(N) &word, integer e, integer size] = bits(size) value
    assert e >= 0 && (e+1)*size <= N;
    word[(e+1)*size-1:e*size] = value;
    return;
