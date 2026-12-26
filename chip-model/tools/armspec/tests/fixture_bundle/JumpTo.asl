// JumpTo()
// ========

JumpTo(bits(32) address)
    _Next = address[31:1]:'0';
    STATUS.J = '1';
